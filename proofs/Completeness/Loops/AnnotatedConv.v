(* Every derivation of [typing] has an annotation: [typing_ptyping]
   (docs/archive/phase7-proof-plan.md, stage 7.8bf, slice S3).

   The annotation is built node by node from a start [Sd0]/[Sr0] that it
   keeps outside the positions the node owns (its subtree, less the method
   result its parent gives it).  A node sets its own roles first, then builds
   its children left to right, each from the annotation the previous one left;
   a child owns a subtree disjoint from its siblings', so what the others set
   stays ([ptyping_local]).  A use of a copied name sets its subtree to the
   instance of its definition's, which an enclosing [let] built before its
   body_equations.  A binder builds the body_equations at one fresh name and renames it to the
   others ([ptyping_rename_var]). *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.TagGroups.
Require Import Goat.Calculus.Subst.
Require Import Goat.Inference.Renaming.
Require Import Goat.Completeness.Loops.Equations.
Require Import Goat.Completeness.Loops.Annotated.
Require Import Goat.Completeness.Loops.AnnotatedRen.
Require Import Stdlib.Lists.List.
From Stdlib Require Import Lia.
Import ListNotations.

(* ---- paths ---- *)

Definition strip (v w : gpath) : option gpath :=
  let n := length w - length v in
  if Nat.leb (length v) (length w) && (if list_eq_dec Nat.eq_dec (skipn n w) v then true else false)
  then Some (firstn n w) else None.

Lemma strip_app : forall p v, strip v (p ++ v) = Some p.
Proof.
  intros p v. unfold strip. rewrite length_app.
  replace (length p + length v - length v) with (length p) by lia.
  rewrite skipn_app, skipn_all, Nat.sub_diag, skipn_O, firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r.
  cbn [app]. destruct (list_eq_dec Nat.eq_dec v v); [ | contradiction ].
  rewrite (proj2 (Nat.leb_le _ _)) by lia. reflexivity.
Qed.

Lemma strip_some : forall v w p, strip v w = Some p -> w = p ++ v.
Proof.
  intros v w p H. unfold strip in H.
  destruct (Nat.leb (length v) (length w)); [ | discriminate ].
  destruct (list_eq_dec Nat.eq_dec (skipn (length w - length v) w) v) as [E|]; [ | discriminate ].
  cbn in H. injection H as <-. rewrite <- E at 2. symmetry. apply firstn_skipn.
Qed.

Lemma under_dec : forall u q, {under u q} + {~ under u q}.
Proof.
  intros u [w r]. destruct (strip u w) as [p|] eqn:E.
  - left. exists p. exact (strip_some _ _ _ E).
  - right. intros [p Hp]. cbn in Hp. subst w. rewrite strip_app in E. discriminate.
Qed.

Lemma under_len : forall u q, under u q -> length u <= length (fst q).
Proof. intros u q [p Hp]. rewrite Hp, length_app. lia. Qed.

Lemma not_under_child_here : forall i (u : gpath) r, ~ under (i :: u) (u, r).
Proof. intros i u r H. apply under_len in H. cbn in H. lia. Qed.

Lemma under_app_inv : forall p u q, under (p ++ u) q -> under u q.
Proof. intros p u q [p' Hp]. exists (p' ++ p). rewrite Hp, app_assoc. reflexivity. Qed.

Lemma under_siblings : forall i j u q, i <> j -> under (i :: u) q -> under (j :: u) q -> False.
Proof.
  intros i j u [w r] Hij [p Hp] [p' Hp']. cbn in Hp, Hp'. subst w.
  assert (E : (p ++ [i]) ++ u = (p' ++ [j]) ++ u) by (rewrite <- !app_assoc; exact Hp').
  apply app_inv_tail in E. apply (f_equal (@rev nat)) in E. rewrite !rev_app_distr in E. cbn in E.
  injection E as E _. contradiction.
Qed.

Definition Disj (a b : gpath) : Prop := forall q, under a q -> under b q -> False.

Definition PaOk (A : pa) (u : gpath) : Prop := forall x u0, pa_get x A = Some u0 -> Disj u0 u.

Lemma PaOk_child : forall A i u, PaOk A u -> PaOk A (i :: u).
Proof. intros A i u H x u0 Hg q H1 H2. exact (H x u0 Hg q H1 (under_child _ _ _ H2)). Qed.

Lemma PaOk_let : forall A x u, PaOk A u -> PaOk ((x, 0 :: u) :: A) (1 :: u).
Proof.
  intros A x u H y u0 Hg q H1 H2. cbn [pa_get] in Hg. destruct (eq_dec y x).
  - injection Hg as <-. exact (under_siblings 0 1 u q ltac:(discriminate) H1 H2).
  - exact (H y u0 Hg q H1 (under_child _ _ _ H2)).
Qed.

Lemma PaOk_let_pa : forall e1 A x u, PaOk A u -> PaOk (let_pa e1 x u A) (1 :: u).
Proof.
  intros e1 A x u H. unfold let_pa. destruct (is_gen_value e1); [ apply PaOk_let | apply PaOk_child ]; exact H.
Qed.

(* ---- what a node owns ---- *)

Definition Own (u : gpath) (q : gpos) : Prop := under u q /\ q <> (u, ro_res).

Definition Below_annotated_conv (u : gpath) (q : gpos) : Prop := exists j, Own (j :: u) q.

Definition Keep (P : gpos -> Prop) (Sd0 Sd : gpos -> typ) (Sr0 Sr : gpos -> row) : Prop :=
  (forall q, ~ P q -> Sd q = Sd0 q) /\ (forall q, ~ P q -> Sr q = Sr0 q).

Lemma Own_child : forall i u q, Own (i :: u) q -> Own u q.
Proof.
  intros i u q [H Hn]. split; [ exact (under_child _ _ _ H) | ].
  intros ->. exact (not_under_child_here _ _ _ H).
Qed.

Lemma Below_Own : forall u q, Below_annotated_conv u q -> Own u q.
Proof. intros u q [j H]. exact (Own_child _ _ _ H). Qed.

Lemma not_Own_here : forall i (u : gpath) r, ~ Own (i :: u) (u, r).
Proof. intros i u r [H _]. exact (not_under_child_here _ _ _ H). Qed.

Lemma not_Below_here : forall (u : gpath) r, ~ Below_annotated_conv u (u, r).
Proof. intros u r [j H]. exact (not_Own_here _ _ _ H). Qed.

Lemma not_Own_res : forall u, ~ Own u (u, ro_res).
Proof. intros u [_ H]. apply H. reflexivity. Qed.

Lemma Keep_trans : forall P Sd0 Sd1 Sd2 Sr0 Sr1 Sr2, Keep P Sd0 Sd1 Sr0 Sr1 -> Keep P Sd1 Sd2 Sr1 Sr2 ->
  Keep P Sd0 Sd2 Sr0 Sr2.
Proof.
  intros P Sd0 Sd1 Sd2 Sr0 Sr1 Sr2 [H1 H2] [H3 H4].
  split; intros q Hq; [ rewrite H3, H1 | rewrite H4, H2 ]; auto.
Qed.

Lemma Keep_weaken : forall (P P' : gpos -> Prop) Sd0 Sd Sr0 Sr, (forall q, P q -> P' q) ->
  Keep P Sd0 Sd Sr0 Sr -> Keep P' Sd0 Sd Sr0 Sr.
Proof. intros P P' Sd0 Sd Sr0 Sr HP [H1 H2]. split; intros q Hq; [ apply H1 | apply H2 ]; auto. Qed.

(* A sibling built after a child leaves what the child reads. *)
Lemma Keep_Agree : forall A i u j Sd1 Sd2 Sr1 Sr2, PaOk A u -> i <> j ->
  Keep (Own (j :: u)) Sd1 Sd2 Sr1 Sr2 -> Agree A (i :: u) Sd1 Sd2 Sr1 Sr2.
Proof.
  intros A i u j Sd1 Sd2 Sr1 Sr2 HA Hij [H1 H2].
  assert (Hn : forall q, Reads A (i :: u) q -> ~ Own (j :: u) q).
  { intros q [Hq|(x & u0 & Hg & Hq)] [Ho _].
    - exact (under_siblings i j u q Hij Hq Ho).
    - exact (HA x u0 Hg q Hq (under_child _ _ _ Ho)). }
  split; intros q Hq; symmetry; [ apply H1 | apply H2 ]; exact (Hn q Hq).
Qed.

(* ---- updating one position ---- *)

Definition updT (Sd : gpos -> typ) (q : gpos) (T : typ) : gpos -> typ :=
  fun q' => if gpos_eq_dec q' q then T else Sd q'.

Definition updR (Sr : gpos -> row) (q : gpos) (R : row) : gpos -> row :=
  fun q' => if gpos_eq_dec q' q then R else Sr q'.

Lemma updT_at : forall Sd q T, updT Sd q T q = T.
Proof. intros. unfold updT. destruct (gpos_eq_dec q q); [ reflexivity | contradiction ]. Qed.

Lemma updT_other : forall Sd q q' T, q' <> q -> updT Sd q T q' = Sd q'.
Proof. intros. unfold updT. destruct (gpos_eq_dec q' q); [ contradiction | reflexivity ]. Qed.

Lemma updR_at : forall Sr q R, updR Sr q R q = R.
Proof. intros. unfold updR. destruct (gpos_eq_dec q q); [ reflexivity | contradiction ]. Qed.

Lemma updR_other : forall Sr q q' R, q' <> q -> updR Sr q R q' = Sr q'.
Proof. intros. unfold updR. destruct (gpos_eq_dec q' q); [ contradiction | reflexivity ]. Qed.

(* ---- names ---- *)

Definition pa_atoms (A : pa) : atoms := fold_right (fun zu s => add (fst zu) s) empty A.

Lemma pa_atoms_in : forall y A, y `notin` pa_atoms A -> ~ In y (map fst A).
Proof.
  intros y A. induction A as [|[z v] A IH]; cbn [pa_atoms fold_right map fst]; [ intros _ [] | ].
  intros Hy [Hc|Hc]; [ subst; fsetdec | ]. apply IH; [ fold (pa_atoms A) in Hy; fsetdec | exact Hc ].
Qed.

(* ---- keeping ---- *)

Lemma keepT : forall P Sd0 Sd Sr0 Sr q, Keep P Sd0 Sd Sr0 Sr -> ~ P q -> Sd q = Sd0 q.
Proof. intros P Sd0 Sd Sr0 Sr q [H _] Hq. exact (H q Hq). Qed.

Lemma keepR : forall P Sd0 Sd Sr0 Sr q, Keep P Sd0 Sd Sr0 Sr -> ~ P q -> Sr q = Sr0 q.
Proof. intros P Sd0 Sd Sr0 Sr q [_ H] Hq. exact (H q Hq). Qed.

Lemma keep_refl : forall P Sd Sr, Keep P Sd Sd Sr Sr.
Proof. intros. split; reflexivity. Qed.

Lemma keep_updT : forall (P : gpos -> Prop) Sd0 Sd Sr0 Sr q T, Keep P Sd0 Sd Sr0 Sr -> P q ->
  Keep P Sd0 (updT Sd q T) Sr0 Sr.
Proof.
  intros P Sd0 Sd Sr0 Sr q T [H1 H2] Hq. split; [ | exact H2 ].
  intros q' Hq'. rewrite updT_other by (intros ->; contradiction). apply H1, Hq'.
Qed.

Lemma keep_updR : forall (P : gpos -> Prop) Sd0 Sd Sr0 Sr q R, Keep P Sd0 Sd Sr0 Sr -> P q ->
  Keep P Sd0 Sd Sr0 (updR Sr q R).
Proof.
  intros P Sd0 Sd Sr0 Sr q R [H1 H2] Hq. split; [ exact H1 | ].
  intros q' Hq'. rewrite updR_other by (intros ->; contradiction). apply H2, Hq'.
Qed.

Lemma Own_ne_res : forall u r, r <> ro_res -> Own u (u, r).
Proof. intros u r H. split; [ apply under_here | intros E; injection E as E; contradiction ]. Qed.

Lemma Keep_child_trans : forall u i Sd0 Sd1 Sd2 Sr0 Sr1 Sr2,
  Keep (Own u) Sd0 Sd1 Sr0 Sr1 -> Keep (Own (i :: u)) Sd1 Sd2 Sr1 Sr2 -> Keep (Own u) Sd0 Sd2 Sr0 Sr2.
Proof.
  intros u i Sd0 Sd1 Sd2 Sr0 Sr1 Sr2 H1 H2. apply (Keep_trans _ _ Sd1 _ _ Sr1); [ exact H1 | ].
  apply (Keep_weaken (Own (i :: u))); [ apply Own_child | exact H2 ].
Qed.

Definition BelowFrom (u : gpath) (i : nat) (q : gpos) : Prop := exists j, i <= j /\ Own (j :: u) q.

Lemma BelowFrom_Own : forall u i q, BelowFrom u i q -> Own u q.
Proof. intros u i q (j & _ & H). exact (Own_child _ _ _ H). Qed.

Lemma Own_BelowFrom : forall u i q, Own (i :: u) q -> BelowFrom u i q.
Proof. intros u i q H. exists i. split; [ lia | exact H ]. Qed.

Lemma BelowFrom_S : forall u i q, BelowFrom u (S i) q -> BelowFrom u i q.
Proof. intros u i q (j & Hj & H). exists j. split; [ lia | exact H ]. Qed.

Lemma not_BelowFrom_here : forall (u : gpath) i r, ~ BelowFrom u i (u, r).
Proof. intros u i r (j & _ & H). exact (not_Own_here _ _ _ H). Qed.

Lemma not_BelowFrom_res : forall u i j, ~ BelowFrom u i (j :: u, ro_res).
Proof.
  intros u i j (k & _ & [[p Hp] Hne]). cbn in Hp. apply Hne.
  destruct p as [|z p]; [ cbn in Hp; injection Hp as <-; reflexivity | ].
  apply (f_equal (@length nat)) in Hp. rewrite length_app in Hp. cbn in Hp. lia.
Qed.

Lemma Keep_below_trans : forall u i Sd0 Sd1 Sd2 Sr0 Sr1 Sr2,
  Keep (Own u) Sd0 Sd1 Sr0 Sr1 -> Keep (BelowFrom u i) Sd1 Sd2 Sr1 Sr2 -> Keep (Own u) Sd0 Sd2 Sr0 Sr2.
Proof.
  intros u i Sd0 Sd1 Sd2 Sr0 Sr1 Sr2 H1 H2. apply (Keep_trans _ _ Sd1 _ _ Sr1); [ exact H1 | ].
  apply (Keep_weaken (BelowFrom u i)); [ apply BelowFrom_Own | exact H2 ].
Qed.

Lemma Keep_Agree_from : forall A j u i Sd1 Sd2 Sr1 Sr2, PaOk A u -> j < i ->
  Keep (BelowFrom u i) Sd1 Sd2 Sr1 Sr2 -> Agree A (j :: u) Sd1 Sd2 Sr1 Sr2.
Proof.
  intros A j u i Sd1 Sd2 Sr1 Sr2 HA Hji [H1 H2].
  assert (Hn : forall q, Reads A (j :: u) q -> ~ BelowFrom u i q).
  { intros q [Hq|(x & u0 & Hg & Hq)] (k & Hk & [Ho _]).
    - exact (under_siblings j k u q ltac:(lia) Hq Ho).
    - exact (HA x u0 Hg q Hq (under_child _ _ _ Ho)). }
  split; intros q Hq; symmetry; [ apply H1 | apply H2 ]; exact (Hn q Hq).
Qed.

Ltac back :=
  repeat match goal with X := _ |- _ => subst X end;
  repeat match goal with
  | Hk : Keep (Own (_ :: ?u)) ?a ?b _ _ |- context [ ?b (?u, ?r) ] =>
      rewrite (keepT _ _ _ _ _ (u, r) Hk (not_Own_here _ _ _))
  | Hk : Keep (BelowFrom ?u _) ?a ?b _ _ |- context [ ?b (?u, ?r) ] =>
      rewrite (keepT _ _ _ _ _ (u, r) Hk (not_BelowFrom_here _ _ _))
  | Hk : Keep (Own (_ :: ?u)) _ _ ?a ?b |- context [ ?b (?u, ?r) ] =>
      rewrite (keepR _ _ _ _ _ (u, r) Hk (not_Own_here _ _ _))
  | Hk : Keep (BelowFrom ?u _) _ _ ?a ?b |- context [ ?b (?u, ?r) ] =>
      rewrite (keepR _ _ _ _ _ (u, r) Hk (not_BelowFrom_here _ _ _))
  end;
  repeat first [ rewrite updT_at | rewrite updR_at
               | rewrite updT_other by discriminate | rewrite updR_other by discriminate ];
  try reflexivity.

Ltac own := apply Own_ne_res; discriminate.

(* ---- a use of a copied name ---- *)

Definition pr_b (p : gpath) (r : grole) : bool :=
  match p, r with nil, ro_ty | nil, ro_res => true | _, _ => false end.

Lemma pr_b_true : forall p r, pr_b p r = true -> p = nil /\ parent_role r.
Proof.
  intros [|z p] r H; [ | discriminate ].
  destruct r; try discriminate; split; try reflexivity; [ left | right ]; reflexivity.
Qed.

Lemma pr_b_false : forall p r, ~ (p = nil /\ parent_role r) -> pr_b p r = false.
Proof.
  intros p r H. destruct (pr_b p r) eqn:E; [ exfalso; exact (H (pr_b_true _ _ E)) | reflexivity ].
Qed.

Definition cpT (st : tsub) (sr : rsub) (u0 u : gpath) (Sd0 : gpos -> typ) : gpos -> typ := fun q =>
  match strip u (fst q) with
  | Some p => if pr_b p (snd q) then Sd0 q else ap_typ st sr (Sd0 (p ++ u0, snd q))
  | None => Sd0 q
  end.

Definition cpR (st : tsub) (sr : rsub) (u0 u : gpath) (Sr0 : gpos -> row) : gpos -> row := fun q =>
  match strip u (fst q) with
  | Some p => if pr_b p (snd q) then Sr0 q else ap_row st sr (Sr0 (p ++ u0, snd q))
  | None => Sr0 q
  end.

Lemma strip_none : forall u w r, ~ under u (w, r) -> strip u w = None.
Proof.
  intros u w r H. destruct (strip u w) as [p|] eqn:E; [ | reflexivity ].
  exfalso. apply H. exists p. exact (strip_some _ _ _ E).
Qed.

Lemma cp_keep : forall st sr u0 u Sd0 Sr0, Keep (Own u) Sd0 (cpT st sr u0 u Sd0) Sr0 (cpR st sr u0 u Sr0).
Proof.
  intros st sr u0 u Sd0 Sr0.
  assert (H : forall q, ~ Own u q -> strip u (fst q) = None \/ q = (u, ro_res)).
  { intros [w r] Hq. destruct (under_dec u (w, r)) as [Hu|Hu]; [ right | left; exact (strip_none _ _ _ Hu) ].
    destruct (gpos_eq_dec (w, r) (u, ro_res)) as [E|E]; [ exact E | exfalso; apply Hq; split; assumption ]. }
  split; intros q Hq; unfold cpT, cpR; destruct (H q Hq) as [E| ->]; try rewrite E; try reflexivity;
    cbn [fst snd]; rewrite (strip_app nil u : strip u u = Some nil); reflexivity.
Qed.

Lemma ne_parent : forall (p u : gpath) r, ~ (p = nil /\ parent_role r) -> @pair gpath grole (p ++ u) r <> (u, ro_ty).
Proof.
  intros p u r H E. injection E as E1 E2. subst r. apply H. split; [ | left; reflexivity ].
  destruct p as [|z p]; [ reflexivity | ].
  apply (f_equal (@length nat)) in E1. rewrite length_app in E1. cbn in E1. lia.
Qed.

Lemma ne_out : forall u q r, ~ under u q -> q <> (u, r).
Proof. intros u q r H ->. apply H, under_here. Qed.

(* ---- building one binder's body_equations ---- *)

Lemma binder_build : forall (L : vars) D G A sc u e T (mk : atom -> pa) Sd0 Sr0 (P : gpos -> Prop),
  ((forall x, mk x = []) \/ (exists v, forall x, mk x = [(x, v)])) ->
  (forall x, x `notin` L -> exists Sd Sr,
     ptyping_annotated D ((x ~ sc) ++ G) (mk x ++ A) u (open_exp_wrt_exp e (e_fvar_f x)) T Sd Sr /\ Keep P Sd0 Sd Sr0 Sr) ->
  exists (L' : vars) Sd Sr,
    (forall x, x `notin` L' -> ptyping_annotated D ((x ~ sc) ++ G) (mk x ++ A) u (open_exp_wrt_exp e (e_fvar_f x)) T Sd Sr) /\
    Keep P Sd0 Sd Sr0 Sr.
Proof.
  intros L D G A sc u e T mk Sd0 Sr0 P Hmk H.
  destruct (atom_fresh (L `union` dom G `union` fv_exp e `union` pa_atoms A)) as [x0 Hx0].
  destruct (H x0 ltac:(fsetdec)) as (Sd & Sr & Hp & Hk).
  exists (L `union` dom G `union` fv_exp e `union` pa_atoms A `union` {{x0}}), Sd, Sr. split; [ | exact Hk ].
  intros x Hx.
  assert (Hm : pa_ren x0 x (mk x0) = mk x).
  { destruct Hmk as [Hm|(v & Hm)]; rewrite !Hm; [ reflexivity | ].
    cbn [pa_ren map fst snd]. destruct (eq_dec x0 x0); [ reflexivity | contradiction ]. }
  rewrite <- Hm. apply ptyping_rename_var with (x := x0); try assumption; try fsetdec.
  - apply pa_atoms_in. fsetdec.
  - apply pa_atoms_in. fsetdec.
  - destruct Hmk as [Hm'|(v & Hm')]; rewrite Hm'; [ left | right ]; reflexivity.
Qed.

Lemma binder_build_fields : forall (L : vars) D G A sc u i fs R Sd0 Sr0 (P : gpos -> Prop),
  (forall x, x `notin` L -> exists Sd Sr,
     pftyping D ((x ~ sc) ++ G) A u i (open_fields_wrt_exp fs (e_fvar_f x)) R Sd Sr /\ Keep P Sd0 Sd Sr0 Sr) ->
  exists (L' : vars) Sd Sr,
    (forall x, x `notin` L' -> pftyping D ((x ~ sc) ++ G) A u i (open_fields_wrt_exp fs (e_fvar_f x)) R Sd Sr) /\
    Keep P Sd0 Sd Sr0 Sr.
Proof.
  intros L D G A sc u i fs R Sd0 Sr0 P H.
  destruct (atom_fresh (L `union` dom G `union` fv_fields fs `union` pa_atoms A)) as [x0 Hx0].
  destruct (H x0 ltac:(fsetdec)) as (Sd & Sr & Hp & Hk).
  exists (L `union` dom G `union` fv_fields fs `union` pa_atoms A `union` {{x0}}), Sd, Sr. split; [ | exact Hk ].
  intros x Hx. apply pftyping_rename_var with (x := x0); try assumption; try fsetdec;
    apply pa_atoms_in; fsetdec.
Qed.

(* ---- an object's method results ---- *)

Lemma pmeths_res : forall Sd Sd' u Rs i fs R, pmeths Sd u Rs i fs R ->
  (forall j, i <= j -> Sd (j :: u, ro_res) = Sd' (j :: u, ro_res)) -> pmeths Sd' u Rs i fs R.
Proof.
  intros Sd Sd' u Rs i fs R H. induction H; intros Hq.
  - constructor.
  - constructor. apply IHpmeths. intros j Hj. apply Hq. lia.
  - apply PM_meth with (n := n); [ rewrite <- (Hq i ltac:(lia)); assumption | ].
    apply IHpmeths. intros j Hj. apply Hq. lia.
Qed.

Lemma ms_build : forall Rs fs R, meths_shared Rs fs R -> forall u i Sd0,
  exists Sd, pmeths Sd u Rs i fs R /\ (forall q, (forall j, q <> (j :: u, ro_res)) -> Sd q = Sd0 q).
Proof.
  intros Rs fs R H. induction H as [|l e fs T R H IH|l e fs T R n Rr Hu H IH]; intros u i Sd0.
  - exists Sd0. split; [ constructor | reflexivity ].
  - destruct (IH u (S i) Sd0) as (Sd & Hp & Hk). exists Sd. split; [ constructor; exact Hp | exact Hk ].
  - destruct (IH u (S i) Sd0) as (Sd & Hp & Hk). exists (updT Sd (i :: u, ro_res) Rr). split.
    + apply PM_meth with (n := n); [ rewrite updT_at; exact Hu | ].
      apply (pmeths_res Sd); [ exact Hp | ]. intros j Hj. rewrite updT_other; [ reflexivity | ].
      intros E. injection E as E. lia.
    + intros q Hq. rewrite updT_other by apply Hq. apply Hk, Hq.
Qed.

Lemma Own_res_child : forall u j, Own u (j :: u, ro_res).
Proof.
  intros u j. split; [ exists [j]; reflexivity | ].
  intros E. injection E as E. apply (f_equal (@length nat)) in E. cbn in E. lia.
Qed.

(* ---- a group's parameters ---- *)

Definition setpars (Sd0 : gpos -> typ) (u : gpath) (Ts : list typ) : gpos -> typ := fun q =>
  match q with
  | (w, ro_par j) => if list_eq_dec Nat.eq_dec w u then nth j Ts typ_Unit else Sd0 q
  | _ => Sd0 q
  end.

Lemma setpars_at : forall Sd0 u Ts j, setpars Sd0 u Ts (u, ro_par j) = nth j Ts typ_Unit.
Proof. intros. cbn. destruct (list_eq_dec Nat.eq_dec u u); [ reflexivity | contradiction ]. Qed.

Lemma keep_setpars : forall Sd0 Sr0 u Ts, Keep (Own u) Sd0 (setpars Sd0 u Ts) Sr0 Sr0.
Proof.
  intros Sd0 Sr0 u Ts. split; [ | reflexivity ]. intros [w r] Hq. destruct r; try reflexivity.
  cbn. destruct (list_eq_dec Nat.eq_dec w u) as [->|]; [ | reflexivity ].
  exfalso. apply Hq. own.
Qed.

Lemma pars_setpars : forall Sd0 Sd u Ts, (forall j, Sd (u, ro_par j) = setpars Sd0 u Ts (u, ro_par j)) ->
  pars_at Sd u Ts.
Proof. intros Sd0 Sd u Ts H j. rewrite H. apply setpars_at. Qed.

(* ---- arms ---- *)

Lemma arms_find_idx : forall tg ars b, arms_find tg ars = Some b -> In tg (arms_idx ars).
Proof.
  intros tg ars. induction ars as [| |tg' e rest IH]; cbn; intros b H; try discriminate.
  destruct (Nat.eqb tg tg') eqn:E; [ left; symmetry; apply Nat.eqb_eq, E | right; exact (IH b H) ].
Qed.

Definition Built (D : denv) (G : ctx) (e : exp) (T : typ) : Prop :=
  forall A u Sd0 Sr0, PaOk A u -> exists Sd Sr, ptyping_annotated D G A u e T Sd Sr /\ Keep (Own u) Sd0 Sd Sr0 Sr.

Lemma arms_build : forall (L : vars) D G w Ts T ars, NoDup (arms_idx ars) ->
  (forall tg body_equations, arms_find tg ars = Some body_equations -> forall x, x `notin` L ->
     Built D ((x ~ sch_mono (tag_payload w Ts tg)) ++ G) (open_exp_wrt_exp body_equations (e_fvar_f x)) T) ->
  (forall e0, arms_default ars = Some e0 -> Built D G e0 T) ->
  forall A u i Sd0 Sr0, PaOk A u ->
  exists Sd Sr, parms D G A u w Ts T i ars Sd Sr /\ Keep (BelowFrom u i) Sd0 Sd Sr0 Sr.
Proof.
  intros L D G w Ts T ars. induction ars as [|e|tg e rest IH]; intros Hnd Hf Hd A u i Sd0 Sr0 HA.
  - exists Sd0, Sr0. split; [ constructor | apply keep_refl ].
  - destruct (Hd e eq_refl A (i :: u) Sd0 Sr0 (PaOk_child _ _ _ HA)) as (Sd & Sr & Hp & Hk).
    exists Sd, Sr. split; [ constructor; exact Hp | ].
    apply (Keep_weaken (Own (i :: u))); [ apply Own_BelowFrom | exact Hk ].
  - cbn [arms_idx] in Hnd. inversion Hnd as [|? ? Hni Hnd']; subst.
    destruct (binder_build L D G A (sch_mono (tag_payload w Ts tg)) (i :: u) e T (fun _ => []) Sd0 Sr0
               (Own (i :: u)) (or_introl (fun _ => eq_refl))
               (fun x Hx => Hf tg e ltac:(cbn; rewrite Nat.eqb_refl; reflexivity) x Hx A (i :: u) Sd0 Sr0
                              (PaOk_child _ _ _ HA)))
      as (L' & Sd1 & Sr1 & Hp1 & Hk1).
    destruct (IH Hnd' ltac:(intros tg' b Hb; apply Hf; cbn; destruct (Nat.eqb tg' tg) eqn:E;
                             [ apply Nat.eqb_eq in E; subst tg'; exfalso; exact (Hni (arms_find_idx _ _ _ Hb)) | exact Hb ])
                 Hd A u (S i) Sd1 Sr1 HA) as (Sd2 & Sr2 & Hp2 & Hk2).
    exists Sd2, Sr2. split.
    + apply PA_cons with (L := L'); [ | exact Hp2 ].
      intros x Hx. eapply ptyping_local; [ exact (Hp1 x Hx) | ].
      apply (Keep_Agree_from A i u (S i)); [ exact HA | lia | exact Hk2 ].
    + apply (Keep_trans _ _ Sd1 _ _ Sr1).
      * apply (Keep_weaken (Own (i :: u))); [ apply Own_BelowFrom | exact Hk1 ].
      * apply (Keep_weaken (BelowFrom u (S i))); [ apply BelowFrom_S | exact Hk2 ].
Qed.

(* ---- the conversion ---- *)

Lemma not_Own_sib : forall i j u r, i <> j -> ~ Own (i :: u) (@pair gpath grole (j :: u) r).
Proof. intros i j u r Hij [H _]. exact (under_siblings i j u _ Hij H (under_here _ _)). Qed.

Lemma let_pa_app : forall e1 x u A,
  let_pa e1 x u A = (fun z => if is_gen_value e1 then [(z, 0 :: u)] else []) x ++ A.
Proof. intros. unfold let_pa. destruct (is_gen_value e1); reflexivity. Qed.

Ltac child IH A u i Sd Sr :=
  let Sd' := fresh "Sd" in let Sr' := fresh "Sr" in let Hp := fresh "Hp" in let Hk := fresh "Hk" in
  destruct (IH A (i :: u) Sd Sr ltac:(apply PaOk_child; assumption)) as (Sd' & Sr' & Hp & Hk).

Ltac loc Hp A i u j :=
  eapply ptyping_local; [ exact Hp | apply (Keep_Agree A i u j); [ assumption | discriminate | assumption ] ].

Theorem typing_ptyping_mut :
  (forall D G e T, typing D G e T -> Built D G e T) /\
  (forall D G fs R, field_typing D G fs R -> forall A u i Sd0 Sr0, PaOk A u ->
     exists Sd Sr, pftyping D G A u i fs R Sd Sr /\ Keep (BelowFrom u i) Sd0 Sd Sr0 Sr).
Proof.
  apply typing_field_mutind.
  - (* T_Var *)
    intros D G x s T Hu Hb [st [sr Hi]] A u Sd0 Sr0 HA.
    destruct (pa_get x A) as [u0|] eqn:Eg.
    + exists (updT (cpT st sr u0 u Sd0) (u, ro_ty) T), (cpR st sr u0 u Sr0). split.
      * apply P_Var_annotated with (s := s) (st := st) (sr := sr); try assumption; [ unfold at_ty; apply updT_at | ].
        intros u1 Hg. rewrite Eg in Hg. injection Hg as <-.
        assert (Hout : forall p r, ~ under u (p ++ u0, r))
          by (intros p r Hc; exact (HA x u0 Eg _ (under_app p u0 r) Hc)).
        split.
        -- intros p r Hpr. rewrite updT_other by exact (ne_parent _ _ _ Hpr).
           rewrite updT_other by exact (ne_out _ _ _ (Hout p r)).
           unfold cpT. cbn [fst snd]. rewrite strip_app, pr_b_false by exact Hpr.
           rewrite (strip_none _ _ _ (Hout p r)). reflexivity.
        -- intros p r Hpr. unfold cpR. cbn [fst snd]. rewrite strip_app, pr_b_false by exact Hpr.
           rewrite (strip_none _ _ _ (Hout p r)). reflexivity.
      * apply keep_updT; [ apply cp_keep | own ].
    + exists (updT Sd0 (u, ro_ty) T), Sr0. split.
      * apply P_Var_annotated with (s := s) (st := st) (sr := sr); try assumption; [ unfold at_ty; apply updT_at | ].
        intros u1 Hg. rewrite Eg in Hg. discriminate.
      * apply keep_updT; [ apply keep_refl | own ].
  - intros D G n T Hu Hs A u Sd0 Sr0 HA. exists (updT Sd0 (u, ro_ty) T), Sr0.
    split; [ apply P_Num_annotated; [ assumption | assumption | apply updT_at ] | apply keep_updT; [ apply keep_refl | own ] ].
  - intros D G d Hu A u Sd0 Sr0 HA. exists (updT Sd0 (u, ro_ty) typ_Float), Sr0.
    split; [ apply P_Dec_annotated; [ assumption | apply updT_at ] | apply keep_updT; [ apply keep_refl | own ] ].
  - intros D G Hu A u Sd0 Sr0 HA. exists (updT Sd0 (u, ro_ty) typ_Bool), Sr0.
    split; [ apply P_True_annotated; [ assumption | apply updT_at ] | apply keep_updT; [ apply keep_refl | own ] ].
  - intros D G Hu A u Sd0 Sr0 HA. exists (updT Sd0 (u, ro_ty) typ_Bool), Sr0.
    split; [ apply P_False_annotated; [ assumption | apply updT_at ] | apply keep_updT; [ apply keep_refl | own ] ].
  - (* T_Abs *)
    intros L D G e T1 T2 Hb IH A u Sd0 Sr0 HA.
    set (Sd0a := updT (updT Sd0 (u, ro_ty) (typ_Arrow T1 T2)) (u, ro_arg) T1).
    destruct (binder_build L D G A (sch_mono T1) (0 :: u) e T2 (fun _ => []) Sd0a Sr0 (Own (0 :: u))
               (or_introl (fun _ => eq_refl))
               (fun x Hx => IH x Hx A (0 :: u) Sd0a Sr0 (PaOk_child _ _ _ HA)))
      as (L' & Sd & Sr & Hp & Hk).
    exists Sd, Sr. split.
    + apply P_Abs_annotated with (L := L'); [ exact Hp | | unfold at_ty ]; back.
    + apply (Keep_child_trans u 0 _ Sd0a _ _ Sr0); [ | exact Hk ].
      apply keep_updT; [ apply keep_updT; [ apply keep_refl | own ] | own ].
  - (* T_App *)
    intros D G e1 e2 T1 T2 H1 IH1 H2 IH2 A u Sd0 Sr0 HA.
    set (Sd0a := updT Sd0 (u, ro_ty) T2).
    child IH1 A u 0 Sd0a Sr0. child IH2 A u 1 Sd Sr.
    exists Sd1, Sr1. split.
    + apply P_App_annotated with (T1 := T1); [ loc Hp A 0 u 1 | exact Hp0 | unfold at_ty; back ].
    + apply (Keep_child_trans u 1 _ Sd _ _ Sr); [ | exact Hk0 ].
      apply (Keep_child_trans u 0 _ Sd0a _ _ Sr0); [ | exact Hk ].
      apply keep_updT; [ apply keep_refl | own ].
  - (* T_Let *)
    intros L D G e1 e2 T1 T2 k rk Tm Hgv Hlp H1 IH1 Hb IH2 A u Sd0 Sr0 HA.
    set (Sd0a := updT Sd0 (u, ro_ty) T2).
    child IH1 A u 0 Sd0a Sr0.
    destruct (binder_build L D G A (gen (pin_ctx Tm G) T1 k rk) (1 :: u) e2 T2 (fun z => [(z, 0 :: u)]) Sd Sr
               (Own (1 :: u)) (or_intror (ex_intro _ (0 :: u) (fun _ => eq_refl)))
               (fun x Hx => IH2 x Hx ((x, 0 :: u) :: A) (1 :: u) Sd Sr (PaOk_let _ _ _ HA)))
      as (L' & Sd' & Sr' & Hp' & Hk').
    exists Sd', Sr'. split.
    + apply P_Let_annotated with (L := L') (T1 := T1) (k := k) (rk := rk) (Tm := Tm); try assumption;
        [ unfold ext_env; loc Hp A 0 u 1 | unfold at_ty; back ].
    + apply (Keep_child_trans u 1 _ Sd _ _ Sr); [ | exact Hk' ].
      apply (Keep_child_trans u 0 _ Sd0a _ _ Sr0); [ | exact Hk ].
      apply keep_updT; [ apply keep_refl | own ].
  - (* T_LetMono *)
    intros L D G e1 e2 T1 T2 H1 IH1 Hb IH2 A u Sd0 Sr0 HA.
    set (Sd0a := updT Sd0 (u, ro_ty) T2).
    child IH1 A u 0 Sd0a Sr0.
    assert (HIH : forall x, x `notin` L -> exists Sd' Sr',
      ptyping_annotated D ((x ~ sch_mono T1) ++ G) ((fun z => if is_gen_value e1 then [(z, 0 :: u)] else []) x ++ A)
        (1 :: u) (open_exp_wrt_exp e2 (e_fvar_f x)) T2 Sd' Sr' /\ Keep (Own (1 :: u)) Sd Sd' Sr Sr').
    { intros x Hx. cbv beta. rewrite <- let_pa_app. exact (IH2 x Hx _ (1 :: u) Sd Sr (PaOk_let_pa e1 A x u HA)). }
    destruct (binder_build L D G A (sch_mono T1) (1 :: u) e2 T2
               (fun z => if is_gen_value e1 then [(z, 0 :: u)] else []) Sd Sr (Own (1 :: u))
               ltac:(destruct (is_gen_value e1); [ right; exists (0 :: u); reflexivity | left; reflexivity ])
               HIH)
      as (L' & Sd' & Sr' & Hp' & Hk').
    exists Sd', Sr'. split.
    + apply P_LetMono_annotated with (L := L') (T1 := T1); [ loc Hp A 0 u 1 | | unfold at_ty; back ].
      intros x Hx. rewrite let_pa_app. cbv beta. exact (Hp' x Hx).
    + apply (Keep_child_trans u 1 _ Sd _ _ Sr); [ | exact Hk' ].
      apply (Keep_child_trans u 0 _ Sd0a _ _ Sr0); [ | exact Hk ].
      apply keep_updT; [ apply keep_refl | own ].
  - (* T_Letrec *)
    intros L D G fs e2 R T k rk Hfg Hf IHf Hb IH2 A u Sd0 Sr0 HA.
    set (Sd0a := updT (updT Sd0 (u, ro_ty) T) (0 :: u, ro_ty) (typ_Record R)).
    destruct (binder_build_fields L _ G A (sch_mono (typ_Record R)) (0 :: u) 0 fs R Sd0a Sr0
               (BelowFrom (0 :: u) 0)
               (fun p Hp => IHf p Hp A (0 :: u) 0 Sd0a Sr0 (PaOk_child _ _ _ HA)))
      as (Lf & Sd & Sr & Hpf & Hkf).
    destruct (binder_build L D G A (gen G (typ_Record R) k rk) (1 :: u) e2 T (fun z => [(z, 0 :: u)]) Sd Sr
               (Own (1 :: u)) (or_intror (ex_intro _ (0 :: u) (fun _ => eq_refl)))
               (fun x Hx => IH2 x Hx ((x, 0 :: u) :: A) (1 :: u) Sd Sr (PaOk_let _ _ _ HA)))
      as (L' & Sd' & Sr' & Hp' & Hk').
    exists Sd', Sr'. split.
    + apply P_Letrec with (L := Lf `union` L') (R := R) (k := k) (rk := rk); [ assumption | | | | ].
      * intros p Hp. eapply (proj1 (proj2 ptyping_local_mut)); [ unfold grp_env_annotated; apply Hpf; fsetdec | ].
        apply (Keep_Agree A 0 u 1); [ assumption | discriminate | exact Hk' ].
      * unfold at_ty. rewrite (keepT _ _ _ _ _ _ Hk' (not_Own_sib 1 0 u ro_ty ltac:(discriminate))).
        rewrite (keepT _ _ _ _ _ _ Hkf (not_BelowFrom_here _ _ _)). unfold Sd0a. apply updT_at.
      * intros p Hp. apply Hp'. fsetdec.
      * unfold at_ty. rewrite (keepT _ _ _ _ _ _ Hk' (not_Own_here _ _ _)).
        rewrite (keepT _ _ _ _ _ (u, ro_ty) Hkf (fun H => not_Own_here 0 u ro_ty (BelowFrom_Own _ _ _ H))).
        unfold Sd0a. rewrite updT_other by (intros E; injection E as E; apply (f_equal (@length nat)) in E; cbn in E; lia).
        apply updT_at.
    + apply (Keep_child_trans u 1 _ Sd _ _ Sr); [ | exact Hk' ].
      apply (Keep_trans _ _ Sd0a _ _ Sr0).
      * apply keep_updT; [ apply keep_updT; [ apply keep_refl | own ] | ].
        split; [ exists [0]; reflexivity | discriminate ].
      * apply (Keep_weaken (BelowFrom (0 :: u) 0)); [ | exact Hkf ].
        intros q Hq. exact (Own_child _ _ _ (BelowFrom_Own _ _ _ Hq)).
  - (* T_Record *)
    intros D G fs R Hf IH Hnm Hd A u Sd0 Sr0 HA.
    set (Sd0a := updT Sd0 (u, ro_ty) (typ_Record R)).
    destruct (IH A u 0 Sd0a Sr0 HA) as (Sd & Sr & Hp & Hk).
    exists Sd, Sr. split.
    + apply P_Record; [ exact Hp | assumption | assumption | unfold at_ty; back ].
    + apply (Keep_below_trans u 0 _ Sd0a _ _ Sr0); [ | exact Hk ].
      apply keep_updT; [ apply keep_refl | own ].
  - (* T_Obj *)
    intros D G fs R Rt Hf IH Hms Hd A u Sd0 Sr0 HA.
    destruct (ms_build _ _ _ Hms u 0 (updT Sd0 (u, ro_ty) (typ_Record R))) as (Sd0a & Hpm & Hkm).
    set (Sr0a := updR Sr0 (u, ro_tail) Rt).
    destruct (IH A u 0 Sd0a Sr0a HA) as (Sd & Sr & Hp & Hk).
    exists Sd, Sr. split.
    + apply P_Obj with (Rt := Rt); [ exact Hp | | assumption | | unfold at_ty ].
      * apply (pmeths_res Sd0a); [ exact Hpm | ]. intros j _.
        symmetry. exact (keepT _ _ _ _ _ _ Hk (not_BelowFrom_res _ _ _)).
      * rewrite (keepR _ _ _ _ _ _ Hk (not_BelowFrom_here _ _ _)). apply updR_at.
      * rewrite (keepT _ _ _ _ _ _ Hk (not_BelowFrom_here _ _ _)).
        rewrite Hkm by (intros j E; injection E as E; apply (f_equal (@length nat)) in E; cbn in E; lia).
        apply updT_at.
    + apply (Keep_below_trans u 0 _ Sd0a _ _ Sr0a); [ | exact Hk ].
      apply keep_updR; [ | own ]. split; [ | reflexivity ].
      intros q Hq. destruct (gpos_eq_dec q (u, ro_ty)) as [->|Hne]; [ exfalso; apply Hq; own | ].
      rewrite Hkm; [ apply updT_other, Hne | ].
      intros j ->. apply Hq, Own_res_child.
  - (* T_Proj *)
    intros D G e l T R Ht IH A u Sd0 Sr0 HA.
    set (Sd0a := updT Sd0 (u, ro_ty) T). set (Sr0a := updR Sr0 (u, ro_rest) R).
    child IH A u 0 Sd0a Sr0a.
    exists Sd, Sr. split.
    + apply P_Proj with (R := R); [ exact Hp | back | unfold at_ty; back ].
    + apply (Keep_child_trans u 0 _ Sd0a _ _ Sr0a); [ | exact Hk ].
      apply keep_updR; [ apply keep_updT; [ apply keep_refl | own ] | own ].
  - (* T_ConvD *)
    intros D G e T T' Ht IH Hteq A u Sd0 Sr0 HA.
    destruct (IH A u Sd0 Sr0 HA) as (Sd & Sr & Hp & Hk).
    exists (updT Sd (u, ro_ty) T'), Sr. split.
    + apply P_ConvD with (T := T) (Sd' := Sd); [ exact Hp | exact Hteq | | apply updT_at ].
      intros q Hq. symmetry. apply updT_other, Hq.
    + apply keep_updT; [ exact Hk | own ].
  - intros D G Hu A u Sd0 Sr0 HA. exists (updT Sd0 (u, ro_ty) typ_Unit), Sr0.
    split; [ apply P_Unit_annotated; [ assumption | apply updT_at ] | apply keep_updT; [ apply keep_refl | own ] ].
  - intros D G q Hu A u Sd0 Sr0 HA. exists (updT Sd0 (u, ro_ty) typ_String), Sr0.
    split; [ apply P_Str_annotated; [ assumption | apply updT_at ] | apply keep_updT; [ apply keep_refl | own ] ].
  - (* T_If *)
    intros D G e1 e2 e3 T H1 IH1 H2 IH2 H3 IH3 A u Sd0 Sr0 HA.
    set (Sd0a := updT Sd0 (u, ro_ty) T).
    child IH1 A u 0 Sd0a Sr0. child IH2 A u 1 Sd Sr. child IH3 A u 2 Sd1 Sr1.
    exists Sd2, Sr2. split.
    + apply P_If_annotated; [ | loc Hp0 A 1 u 2 | exact Hp1 | unfold at_ty; back ].
      eapply ptyping_local; [ eapply ptyping_local; [ exact Hp | exact (Keep_Agree A 0 u 1 _ _ _ _ HA ltac:(discriminate) Hk0) ]
                            | exact (Keep_Agree A 0 u 2 _ _ _ _ HA ltac:(discriminate) Hk1) ].
    + apply (Keep_child_trans u 2 _ Sd1 _ _ Sr1); [ | exact Hk1 ].
      apply (Keep_child_trans u 1 _ Sd _ _ Sr); [ | exact Hk0 ].
      apply (Keep_child_trans u 0 _ Sd0a _ _ Sr0); [ | exact Hk ].
      apply keep_updT; [ apply keep_refl | own ].
  - (* T_ToFloat *)
    intros D G e T Ht IH Hs A u Sd0 Sr0 HA.
    set (Sd0a := updT Sd0 (u, ro_ty) typ_Float).
    child IH A u 0 Sd0a Sr0.
    exists Sd, Sr. split.
    + apply P_ToFloat_annotated with (T := T); [ exact Hp | exact Hs | unfold at_ty; back ].
    + apply (Keep_child_trans u 0 _ Sd0a _ _ Sr0); [ | exact Hk ].
      apply keep_updT; [ apply keep_refl | own ].
  - (* T_Bin *)
    intros D G e1 o e2 T1 T2 T H1 IH1 H2 IH2 Hs A u Sd0 Sr0 HA.
    set (Sd0a := updT (updT Sd0 (u, ro_ty) T) (u, ro_opnd) T1).
    child IH1 A u 0 Sd0a Sr0. child IH2 A u 1 Sd Sr.
    exists Sd1, Sr1. split.
    + apply P_Bin with (T1 := T1) (T2 := T2); [ loc Hp A 0 u 1 | exact Hp0 | exact Hs | back | unfold at_ty; back ].
    + apply (Keep_child_trans u 1 _ Sd _ _ Sr); [ | exact Hk0 ].
      apply (Keep_child_trans u 0 _ Sd0a _ _ Sr0); [ | exact Hk ].
      apply keep_updT; [ apply keep_updT; [ apply keep_refl | own ] | own ].
  - (* T_Spread *)
    intros D G e1 l e2 P T R H1 IH1 H2 IH2 A u Sd0 Sr0 HA.
    set (Sd0a := updT (updT (updT Sd0 (u, ro_ty) (typ_Record (row_Ext l T R))) (u, ro_pres) P) (u, ro_fld) T).
    set (Sr0a := updR Sr0 (u, ro_rest) R).
    child IH1 A u 0 Sd0a Sr0a. child IH2 A u 1 Sd Sr.
    exists Sd1, Sr1. split.
    + apply P_Spread with (P := P); [ loc Hp A 0 u 1 | exact Hp0 | back | back | back | unfold at_ty; back ].
    + apply (Keep_child_trans u 1 _ Sd _ _ Sr); [ | exact Hk0 ].
      apply (Keep_child_trans u 0 _ Sd0a _ _ Sr0a); [ | exact Hk ].
      apply keep_updR; [ | own ]. apply keep_updT; [ apply keep_updT; [ apply keep_updT; [ apply keep_refl | own ] | own ] | own ].
  - (* T_SpreadL *)
    intros D G e1 l e2 T R H1 IH1 Hl H2 IH2 A u Sd0 Sr0 HA.
    set (Sd0a := updT (updT (updT Sd0 (u, ro_ty) (typ_Record (row_Ext l T R))) (u, ro_pres) typ_Bool) (u, ro_fld) T).
    set (Sr0a := updR Sr0 (u, ro_rest) R).
    child IH1 A u 0 Sd0a Sr0a. child IH2 A u 1 Sd Sr.
    exists Sd1, Sr1. split.
    + apply P_SpreadL; [ loc Hp A 0 u 1 | exact Hl | exact Hp0 | back | back | back | unfold at_ty; back ].
    + apply (Keep_child_trans u 1 _ Sd _ _ Sr); [ | exact Hk0 ].
      apply (Keep_child_trans u 0 _ Sd0a _ _ Sr0a); [ | exact Hk ].
      apply keep_updR; [ | own ]. apply keep_updT; [ apply keep_updT; [ apply keep_updT; [ apply keep_refl | own ] | own ] | own ].
  - (* T_Restrict *)
    intros D G e l R0 T R Ht IH Hrm A u Sd0 Sr0 HA.
    set (Sd0a := updT (updT Sd0 (u, ro_ty) (typ_Record R)) (u, ro_fld) T).
    set (Sr0a := updR Sr0 (u, ro_rest) R).
    child IH A u 0 Sd0a Sr0a.
    exists Sd, Sr. split.
    + apply P_Restrict with (R0 := R0) (T := T); [ exact Hp | exact Hrm | back | back | unfold at_ty; back ].
    + apply (Keep_child_trans u 0 _ Sd0a _ _ Sr0a); [ | exact Hk ].
      apply keep_updR; [ | own ]. apply keep_updT; [ apply keep_updT; [ apply keep_refl | own ] | own ].
  - (* T_Fold *)
    intros D G e B Hlc Hgd Ht IH A u Sd0 Sr0 HA.
    set (Sd0a := updT Sd0 (u, ro_ty) (typ_Mu B)).
    child IH A u 0 Sd0a Sr0.
    exists Sd, Sr. split.
    + apply P_Fold; [ exact Hlc | exact Hgd | exact Hp | unfold at_ty; back ].
    + apply (Keep_child_trans u 0 _ Sd0a _ _ Sr0); [ | exact Hk ].
      apply keep_updT; [ apply keep_refl | own ].
  - (* T_Unfold *)
    intros D G e B Hlc Hgd Ht IH A u Sd0 Sr0 HA.
    set (Sd0a := updT Sd0 (u, ro_ty) (open_typ 0 (typ_Mu B) B)).
    child IH A u 0 Sd0a Sr0.
    exists Sd, Sr. split.
    + apply P_Unfold; [ exact Hlc | exact Hgd | exact Hp | unfold at_ty; back ].
    + apply (Keep_child_trans u 0 _ Sd0a _ _ Sr0); [ | exact Hk ].
      apply keep_updT; [ apply keep_refl | own ].
  - (* T_Con *)
    intros D G w tg e Ts Hlt Ht IH A u Sd0 Sr0 HA.
    set (Sd0a := updT (setpars Sd0 u Ts) (u, ro_ty) (typ_Grp w (spine Ts))).
    child IH A u 0 Sd0a Sr0.
    exists Sd, Sr. split.
    + apply P_Con; [ exact Hlt | exact Hp | | unfold at_ty; back ].
      apply (pars_setpars Sd0). intros j. back.
    + apply (Keep_child_trans u 0 _ Sd0a _ _ Sr0); [ | exact Hk ].
      apply keep_updT; [ apply keep_setpars | own ].
  - (* T_Match *)
    intros L D G w Ts e ars T Ht IHe Hwf Harm IHarm Hdef IHdef A u Sd0 Sr0 HA.
    set (Sd0a := updT (setpars Sd0 u Ts) (u, ro_ty) T).
    child IHe A u 0 Sd0a Sr0.
    destruct (arms_build L D G w Ts T ars (proj1 Hwf) IHarm IHdef A u 1 Sd Sr HA) as (Sd' & Sr' & Hpa & Hka).
    exists Sd', Sr'. split.
    + apply P_Match with (Ts := Ts); [ | exact Hwf | exact Hpa | | unfold at_ty; back ].
      * eapply ptyping_local; [ exact Hp | apply (Keep_Agree_from A 0 u 1); [ exact HA | lia | exact Hka ] ].
      * apply (pars_setpars Sd0). intros j. back.
    + apply (Keep_below_trans u 1 _ Sd _ _ Sr); [ | exact Hka ].
      apply (Keep_child_trans u 0 _ Sd0a _ _ Sr0); [ | exact Hk ].
      apply keep_updT; [ apply keep_setpars | own ].
  - intros D G Hu A u i Sd0 Sr0 HA. exists Sd0, Sr0. split; [ constructor; exact Hu | apply keep_refl ].
  - intros D G l e T fs R Ht IH1 Hf IH2 A u i Sd0 Sr0 HA.
    destruct (IH1 A (i :: u) Sd0 Sr0 (PaOk_child _ _ _ HA)) as (Sd1 & Sr1 & Hp1 & Hk1).
    destruct (IH2 A u (S i) Sd1 Sr1 HA) as (Sd2 & Sr2 & Hp2 & Hk2).
    exists Sd2, Sr2. split.
    + apply PF_cons; [ | exact Hp2 ].
      eapply ptyping_local; [ exact Hp1 | apply (Keep_Agree_from A i u (S i)); [ exact HA | lia | exact Hk2 ] ].
    + apply (Keep_trans _ _ Sd1 _ _ Sr1).
      * apply (Keep_weaken (Own (i :: u))); [ apply Own_BelowFrom | exact Hk1 ].
      * apply (Keep_weaken (BelowFrom u (S i))); [ apply BelowFrom_S | exact Hk2 ].
  - intros D G l e T fs R Ht IH1 Hf IH2 A u i Sd0 Sr0 HA.
    destruct (IH1 A (i :: u) Sd0 Sr0 (PaOk_child _ _ _ HA)) as (Sd1 & Sr1 & Hp1 & Hk1).
    destruct (IH2 A u (S i) Sd1 Sr1 HA) as (Sd2 & Sr2 & Hp2 & Hk2).
    exists Sd2, Sr2. split.
    + apply PF_meth; [ | exact Hp2 ].
      eapply ptyping_local; [ exact Hp1 | apply (Keep_Agree_from A i u (S i)); [ exact HA | lia | exact Hk2 ] ].
    + apply (Keep_trans _ _ Sd1 _ _ Sr1).
      * apply (Keep_weaken (Own (i :: u))); [ apply Own_BelowFrom | exact Hk1 ].
      * apply (Keep_weaken (BelowFrom u (S i))); [ apply BelowFrom_S | exact Hk2 ].
Qed.

Theorem typing_ptyping : forall D G e T, typing D G e T -> exists Sd Sr, ptyping_annotated D G nil nil e T Sd Sr.
Proof.
  intros D G e T H.
  destruct (proj1 typing_ptyping_mut D G e T H nil nil (fun _ => typ_Unit) (fun _ => row_Empty)
              ltac:(intros x u0 Hg; discriminate)) as (Sd & Sr & Hp & _).
  exists Sd, Sr. exact Hp.
Qed.
