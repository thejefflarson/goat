(* A function whose parameter meets the type of its slot only up to unrolling
   (stage 7.12 of docs/archive/phase7-proof-plan.md).

   The parameter of [fun x => b] has the type [X] and its slot wants [X'] with
   [chain cs X' X].  Writing the coercions at every use of the parameter keeps
   [erase] where it is: [param_co cs b] is [b] with each use of its parameter
   [x] replaced by [coerce cs x], which erases to [x].  A coercion of a variable
   is a syntactic value ([is_gen_value]), so the substitution lemma applies. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.Subst.
Require Import Goat.Soundness.Sound.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Inference.Elaboration.Close.
Require Import Goat.Inference.Infer.
Require Import Goat.Inference.Elaboration.Elab.
Require Import Stdlib.Lists.List.
Import ListNotations.
From Stdlib Require Import Lia.

Definition param_co (cs : list dir) (b : exp) : exp :=
  let x := fresh_var nil b in
  cl 0 x (open_exp_wrt_exp b (coerce cs (e_fvar_f x))).

Lemma fresh_nil_notin : forall b, fresh_var nil b `notin` fv_exp b.
Proof.
  intros b. unfold fresh_var. intro H.
  apply (fresh_not_in (AtomSetImpl.elements (dom (@nil (atom * scheme)) `union` fv_exp b))).
  apply In_elements. apply AtomSetFacts.union_iff. right. exact H.
Qed.

Lemma subst_coerce : forall cs e u x,
  subst_exp u x (coerce cs e) = coerce cs (subst_exp u x e).
Proof.
  induction cs as [|d cs IH]; intros e u x; cbn [coerce]; [ reflexivity | ].
  rewrite IH. destruct d; reflexivity.
Qed.

Lemma lce_coerce_var : forall cs y j, lce j (coerce cs (e_fvar_f y)).
Proof. intros cs y j. apply lce_coerce. exact I. Qed.

Lemma is_gen_coerce : forall cs e, is_gen_value e = true -> is_gen_value (coerce cs e) = true.
Proof.
  induction cs as [|d cs IH]; intros e H; cbn [coerce]; [ exact H | apply IH ].
  destruct d; cbn; exact H.
Qed.

Lemma lce_open_closed_mut :
  (forall e k u, (forall j, lce j u) -> lce (S k) e -> lce k (open_exp_wrt_exp_rec k u e)) /\
  (forall fs k u, (forall j, lce j u) -> lcef (S k) fs -> lcef k (open_fields_wrt_exp_rec k u fs)) /\
  (forall ars k u, (forall j, lce j u) -> lcea (S k) ars -> lcea k (open_arms_wrt_exp_rec k u ars)).
Proof.
  apply exp_fields_mutind; intros; clean_goal;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    try exact I; try (split; eauto; fail); try (repeat split; eauto; fail); eauto.
  all: try (simp_cases; first [ lia | exact I | auto ]).
Qed.

Lemma param_co_open : forall cs b y,
  lce 1 b ->
  open_exp_wrt_exp (param_co cs b) (e_fvar_f y) = open_exp_wrt_exp b (coerce cs (e_fvar_f y)).
Proof.
  intros cs b y Hb. unfold param_co.
  set (x := fresh_var nil b).
  assert (Hx : x `notin` fv_exp b) by apply fresh_nil_notin.
  unfold open_exp_wrt_exp.
  rewrite (proj1 open_cl_mut) by (apply (proj1 lce_open_closed_mut); [ intro j; apply lce_coerce_var | exact Hb ]).
  rewrite (proj1 subst_open_rec_mut) by constructor.
  rewrite subst_coerce, subst_self, (subst_exp_fresh_eq _ _ _ Hx). reflexivity.
Qed.

Lemma fv_erase_mut :
  (forall e, fv_exp (erase e) [<=] fv_exp e) /\
  (forall fs, fv_fields (erase_fields fs) [<=] fv_fields fs) /\
  (forall ars, fv_arms (erase_arms ars) [<=] fv_arms ars).
Proof.
  apply exp_fields_mutind; intros; cbn [erase erase_fields erase_arms fv_exp fv_fields fv_arms];
    try fsetdec.
Qed.

Lemma erase_param_co : forall cs b,
  lce 1 b -> erase (param_co cs b) = erase b.
Proof.
  intros cs b Hb. unfold param_co.
  set (x := fresh_var nil b).
  assert (Hx : x `notin` fv_exp b) by apply fresh_nil_notin.
  rewrite (proj1 erase_cl_mut), erase_open, erase_coerce. cbn [erase].
  apply (proj1 cl_open_mut).
  - apply (proj1 lce_erase_mut). exact Hb.
  - intro H. apply Hx. exact (proj1 fv_erase_mut b x H).
Qed.

Lemma lce_param_co : forall cs b, lce 1 b -> lce 1 (param_co cs b).
Proof.
  intros cs b Hb. unfold param_co.
  apply (proj1 lce_cl_mut).
  apply (proj1 lce_open_closed_mut); [ intro j; apply lce_coerce_var | exact Hb ].
Qed.

Lemma open_coerce_rec : forall cs e k u,
  open_exp_wrt_exp_rec k u (coerce cs e) = coerce cs (open_exp_wrt_exp_rec k u e).
Proof.
  induction cs as [|d cs IH]; intros e k u; cbn [coerce]; [ reflexivity | ].
  rewrite IH. destruct d; reflexivity.
Qed.

(* The coercions [cs] on the result of a function, written under its lambda. *)
Lemma abs_res_typing : forall D G b X Y Y' cs,
  typing D G (e_abs b) (typ_Arrow X Y) -> chain cs Y Y' ->
  typing D G (e_abs (coerce cs b)) (typ_Arrow X Y').
Proof.
  intros D G b X Y Y' cs Hty Hc.
  destruct (abs_inv _ _ _ _ Hty) as (L & T1 & T2 & Hbody & Hteq).
  destruct (teqD_Arrow_inv _ _ _ _ Hteq) as (A1 & B1 & Heq & Ha & Hb).
  injection Heq as <- <-.
  eapply T_ConvD; [ | apply teqD_Arrow; [ exact Ha | apply teqD_refl ] ].
  apply (T_Abs L). intros x Hx0.
  unfold open_exp_wrt_exp. rewrite open_coerce_rec.
  eapply coerce_typing; [ exact Hc | ].
  eapply T_ConvD; [ exact (Hbody x Hx0) | exact Hb ].
Qed.

Lemma param_co_typing : forall D S G b X Y X' cs,
  supp_ok D S -> lce 1 b -> chain cs X' X ->
  typing D G (e_abs b) (typ_Arrow X Y) ->
  typing D G (e_abs (param_co cs b)) (typ_Arrow X' Y).
Proof.
  intros D S G b X Y X' cs HS Hlc Hc Hty.
  destruct (abs_inv _ _ _ _ Hty) as (L & T1 & T2 & Hbody & Hteq).
  destruct (teqD_Arrow_inv _ _ _ _ Hteq) as (A1 & B1 & Heq & Ha & Hb).
  injection Heq as <- <-.
  pose proof (typing_uniq _ _ _ _ Hty) as Hu.
  apply (T_Abs (L `union` dom G `union` fv_exp b)). intros y Hy.
  rewrite (param_co_open _ _ _ Hlc).
  pick fresh z for (L `union` dom G `union` fv_exp b `union` {{y}}).
  assert (Hu1 : uniq ((y ~ sch_mono X') ++ G)) by (simpl_alist; solve_uniq).
  assert (Hvar : typing D ((y ~ sch_mono X') ++ G) (e_fvar_f y) X').
  { apply (T_Var D _ y (sch_mono X') X' Hu1); [ simpl; auto | apply inst_mono_self ]. }
  assert (Hcu : typing D ((y ~ sch_mono X') ++ G) (coerce cs (e_fvar_f y)) T1).
  { eapply T_ConvD; [ exact (coerce_typing _ _ _ _ _ _ Hc Hvar) | apply teqD_sym; exact Ha ]. }
  assert (Hw : typing D ((z ~ sch_mono T1) ++ (y ~ sch_mono X') ++ G) (open_exp_wrt_exp b (e_fvar_f z)) T2).
  { apply (typing_weaken D S (z ~ sch_mono T1) (y ~ sch_mono X') G); [ exact HS | apply Hbody; fsetdec | ].
    simpl_alist. solve_uniq. }
  pose proof (typing_subst D S _ z T1 _ T2 _ HS Hw (is_gen_coerce cs (e_fvar_f y) eq_refl) Hcu) as Hs.
  rewrite <- subst_intro in Hs by fsetdec.
  eapply T_ConvD; [ exact Hs | exact Hb ].
Qed.
