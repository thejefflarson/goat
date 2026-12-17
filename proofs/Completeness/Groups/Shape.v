(* Completeness of algorithm W, stage 7.10a: the shape of a recursive group
   (docs/archive/phase7-proof-plan.md).

   W gives a group's members one fresh type variable each ([group_row]) and
   unifies the members' types with them afterwards.  A derivation's rule names
   the group's row [R]; [rll ls R] says that [R] is a closed spine of fields
   with the labels [ls], so that the members, their row and the fresh row line
   up.  [rtys R] lists the entries of [R]: the run's extension ([supds]) sets
   the fresh atoms to them, and [apR_supds_group] says the extended
   substitution takes [group_row] to [R].

   [is_gen_cl] says closing a term over a name does not change whether it is a
   value, which the group's elaborated term needs.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.Subst.
Require Import Goat.Soundness.Sound.
Require Import Goat.Inference.Infer.
Require Import Goat.Inference.Substitutions.
Require Import Goat.Inference.UnifySound.
Require Import Goat.Inference.ElaboratingW.
Require Import Goat.Inference.Elaboration.Close.
Require Import Goat.Completeness.Unifier.BindProp.
Require Import Goat.Completeness.Unifier.RecordRows.
Require Import Goat.Completeness.Unifier.Rows.
Require Import Goat.Completeness.Core.Context.
Require Import Goat.Completeness.Core.Constructs.
Require Import Goat.Completeness.Conversion.Live.
Require Import Goat.Completeness.Conversion.Done.
Require Import Goat.Completeness.Fragment.NoPresenceUnifier.
Require Import Goat.Completeness.Fragment.Kit.
Require Import Goat.Completeness.Fragment.Cases.
Require Import Goat.Completeness.Fragment.TagPayload.
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Import ListNotations.

(* ---- labels ---- *)

Fixpoint flabs (fs : fields) : list label :=
  match fs with
  | fs_nil => nil
  | fs_cons l _ rest => l :: flabs rest
  | fs_meth l _ rest => l :: flabs rest
  end.

Inductive rll : list label -> row -> Prop :=
  | rll_nil : rll nil row_Empty
  | rll_cons : forall l ls T R, rll ls R -> rll (l :: ls) (row_Ext l T R).

Fixpoint rtys (R : row) : list typ :=
  match R with
  | row_Ext _ T R' => T :: rtys R'
  | _ => nil
  end.

Lemma rll_cext : forall ls R, rll ls R -> cext R.
Proof. intros ls R H. induction H; simpl; [ exact I | exact IHrll ]. Qed.

Lemma rll_ap : forall s ls R, rll ls R -> rll ls (apR s R).
Proof. intros s ls R H. induction H; [ constructor | rewrite apR_Ext; constructor; exact IHrll ]. Qed.

Lemma rll_length : forall ls R, rll ls R -> length (rtys R) = length ls.
Proof. intros ls R H. induction H; simpl; [ reflexivity | f_equal; exact IHrll ]. Qed.

Lemma length_flabs : forall fs, length (flabs fs) = nfields fs.
Proof. induction fs as [|l e rest IH|l e rest IH]; simpl; [ reflexivity | f_equal; exact IH | f_equal; exact IH ]. Qed.

Lemma rll_group_row : forall fs n, rll (flabs fs) (group_row fs n).
Proof.
  induction fs as [|l e rest IH|l e rest IH]; intros n; simpl; constructor; apply IH.
Qed.

Lemma flabs_open : forall fs k u, flabs (open_fields_wrt_exp_rec k u fs) = flabs fs.
Proof.
  induction fs as [|l e rest IH|l e rest IH]; intros k u; simpl; [ reflexivity | f_equal; apply IH | f_equal; apply IH ].
Qed.

Lemma infer_fields_flabs : forall fs f D G n s D' R n' fs' H,
  infer_fields f D G fs n = Some (s, D', R, n', fs', H) -> flabs fs' = flabs fs /\ rll (flabs fs) R.
Proof.
  induction fs as [|l e rest IH|l e rest IH]; intros f D G n s D' R n' fs' H Hi; destruct f as [|f]; try discriminate Hi.
  - cbn [infer_fields] in Hi. inversion Hi; subst. split; constructor.
  - cbn [infer_fields] in Hi.
    destruct (infer f D G e n) as [[[[[[s1 D1] T1] n1] e'] H1]|] eqn:E1; [ | discriminate Hi ].
    destruct (infer_fields f D1 (apC s1 G) rest n1) as [[[[[[s2 D2] R2] n2] rest'] H2]|] eqn:E2; [ | discriminate Hi ].
    inversion Hi; subst. destruct (IH _ _ _ _ _ _ _ _ _ _ E2) as [A B].
    simpl. split; [ f_equal; exact A | constructor; exact B ].
Qed.

(* ---- the fresh row of a group ---- *)

Lemma pf_group_row : forall fs n, pf (typ_Record (group_row fs n)).
Proof. induction fs as [|l e rest IH|l e rest IH]; intros n; simpl; [ exact I | exact (conj I (IH _)) | exact (conj I (IH _)) ]. Qed.

Lemma ps_group_row : forall S fs n, ps S (typ_Record (group_row fs n)).
Proof. intros S. induction fs as [|l e rest IH|l e rest IH]; intros n; simpl; [ exact I | exact (conj I (IH _)) | exact (conj I (IH _)) ]. Qed.

Lemma nv_group_row : forall fs n, nv_no_presence_unifier (typ_Record (group_row fs n)).
Proof. induction fs as [|l e rest IH|l e rest IH]; intros n; simpl; [ exact I | exact (conj I (IH _)) | exact (conj I (IH _)) ]. Qed.

Lemma frv_group_row : forall fs n, frv_row (group_row fs n) [<=] {}.
Proof.
  induction fs as [|l e rest IH|l e rest IH]; intros n; simpl; [ fsetdec | | ];
    specialize (IH (Datatypes.S n)); fsetdec.
Qed.

Lemma old_group_row : forall fs n m, n + nfields fs <= m -> forall x, x `in` ftv_row (group_row fs n) -> old m x.
Proof.
  induction fs as [|l e rest IH|l e rest IH]; intros n m Hle x Hx; simpl in Hle, Hx |- *;
    try (exfalso; revert Hx; fsetdec);
    (apply AtomSetFacts.union_iff in Hx; destruct Hx as [Hx|Hx];
     [ apply AtomSetFacts.singleton_iff in Hx; subst x; apply old_ea; lia
     | exact (IH (Datatypes.S n) m ltac:(lia) x Hx) ]).
Qed.

Lemma atT_group_row : forall fs n, atT (n + nfields fs) (typ_Record (group_row fs n)).
Proof.
  intros fs n. split.
  - intros x Hx. exact (old_group_row fs n (n + nfields fs) (le_n _) x Hx).
  - intros q Hq. exfalso. pose proof (frv_group_row fs n q Hq) as H. revert H. fsetdec.
Qed.

Lemma ftv_group_Lx : forall fs Us n L, length Us = nfields fs -> ftv_row (group_row fs n) [<=] Lx n Us L.
Proof.
  induction fs as [|l e rest IH|l e rest IH]; intros Us n L Hl; destruct Us as [|U Us]; simpl in Hl |- *;
    try discriminate Hl; try (intros y Hy; exfalso; revert Hy; fsetdec).
  - intros y Hy. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy].
    + apply AtomSetFacts.singleton_iff in Hy. subst y. apply Lx_sub. apply in_fresh.
    + exact (IH Us (Datatypes.S n) (L `union` {{ ea n }}) (Nat.succ_inj _ _ Hl) y Hy).
  - intros y Hy. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy].
    + apply AtomSetFacts.singleton_iff in Hy. subst y. apply Lx_sub. apply in_fresh.
    + exact (IH Us (Datatypes.S n) (L `union` {{ ea n }}) (Nat.succ_inj _ _ Hl) y Hy).
Qed.

Lemma apR_supds_group : forall fs R n Sg, rll (flabs fs) R -> apR (supds Sg n (rtys R)) (group_row fs n) = R.
Proof.
  induction fs as [|l e rest IH|l e rest IH]; intros R n Sg H; simpl in H |- *; inversion H; subst; simpl; try reflexivity;
    (rewrite apR_Ext; f_equal;
     [ rewrite apT_Var, (supds_below _ (Datatypes.S n) n _ ltac:(lia)); apply supd_same
     | exact (IH _ _ _ H3) ]).
Qed.

Lemma PQ_rtys : forall ls R, rll ls R -> PQ (typ_Record R) -> Forall PQ (rtys R).
Proof.
  intros ls R H. induction H; intros HP; simpl; constructor.
  - destruct HP as [HE Hp]. apply EvT_Record in HE. destruct (EvR_ext_inv _ _ _ HE) as [H1 _].
    exact (conj H1 (proj1 Hp)).
  - apply IHrll. destruct HP as [HE Hp]. apply EvT_Record in HE. destruct (EvR_ext_inv _ _ _ HE) as [_ H2].
    exact (conj (proj2 (EvT_Record _) H2) (proj2 Hp)).
Qed.

(* ---- closing a term over a name keeps it a value ---- *)

Lemma is_gen_cl_mut :
  (forall e k x, is_gen_value (cl k x e) = is_gen_value e) /\
  (forall fs k x, is_gen_fields (clf k x fs) = is_gen_fields fs) /\
  (forall (ars : arms) (k : nat) (x : atom), True).
Proof.
  apply exp_fields_mutind; intros; simpl; try reflexivity;
    try (match goal with |- context [if ?c then _ else _] => destruct c; reflexivity end);
    try rewrite H; try rewrite H0; try reflexivity; try exact I.
Qed.

Lemma is_gen_cl : forall e k x, is_gen_value (cl k x e) = is_gen_value e.
Proof. exact (proj1 is_gen_cl_mut). Qed.

Lemma is_gen_clf : forall fs k x, is_gen_fields (clf k x fs) = is_gen_fields fs.
Proof. exact (proj1 (proj2 is_gen_cl_mut)). Qed.

(* Opening a term with a name keeps it a value or not. *)
Lemma is_gen_open_fvar_mut :
  (forall e k x, is_gen_value (open_exp_wrt_exp_rec k (e_fvar_f x) e) = is_gen_value e) /\
  (forall fs k x, is_gen_fields (open_fields_wrt_exp_rec k (e_fvar_f x) fs) = is_gen_fields fs) /\
  (forall (ars : arms) (k : nat) (x : atom), True).
Proof.
  apply exp_fields_mutind; intros; simpl; try reflexivity;
    try (destruct (lt_eq_lt_dec n k) as [[?|?]|?]; reflexivity);
    try rewrite H; try rewrite H0; try reflexivity; try exact I.
Qed.

Lemma is_gen_open_fvar : forall e x, is_gen_value (open_exp_wrt_exp e (e_fvar_f x)) = is_gen_value e.
Proof. intros e x. exact (proj1 is_gen_open_fvar_mut e 0 x). Qed.

Lemma is_gen_open_fields_fvar : forall fs x, is_gen_fields (open_fields_wrt_exp fs (e_fvar_f x)) = is_gen_fields fs.
Proof. intros fs x. exact (proj1 (proj2 is_gen_open_fvar_mut) fs 0 x). Qed.

Lemma is_fn_group_gen : forall fs, is_fn_group fs = true -> is_gen_fields fs = true.
Proof.
  induction fs as [|l e rest IH|l e rest IH]; intros H; simpl in H |- *; [ reflexivity | | discriminate H ].
  destruct e; try discriminate H. apply Bool.andb_true_iff in H as [_ H]. simpl. exact (IH H).
Qed.
