(* Completeness of algorithm W, stage 7.9g1: the unifier's composed
   substitution leaves no presence variable in a type
   (docs/archive/phase7-proof-plan.md).

   [nv_no_presence_unifier] says every presence of an entry is literally [Unit]: no entry has a
   presence variable.  [rewrite_row] (Inference/Infer.v) binds a row variable to
   [l ^ p : a ; r'] for a fresh presence variable [p], so an intermediate
   substitution of the unifier is not [NvS]; the composition is, because the
   other row's entry for [l] is present and [unify_t] then binds [p] to [Unit].
   [rewrite_row_nv] states that as a condition on the substitution that
   follows: any [NvS] substitution that sends the returned presence to [Unit]
   composes with the rewrite to an [NvS] one and leaves the rest of the row
   [nv_no_presence_unifier].  [unify_nv] is the induction over the fuel, in the shape of
   [unify_pres_aux] (Completeness/Unifier/RecordRows.v) without the derivation's
   substitution: the unifier's success on two [nv_no_presence_unifier] types has an [NvS] result.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Subst.
Require Import Goat.Inference.Infer.
Require Import Goat.Inference.Substitutions.
Require Import Goat.Completeness.Conversion.ImageClass.
Require Import Goat.Completeness.Fragment.NoPresenceUse.
Require Import Stdlib.Lists.List.
Import ListNotations.

(* ---- no presence variables ---- *)

Fixpoint nv_no_presence_unifier (T : typ) {struct T} : Prop :=
  match T with
  | typ_Arrow A B => nv_no_presence_unifier A /\ nv_no_presence_unifier B
  | typ_Record R => nvr R
  | typ_Grp _ A => nv_no_presence_unifier A
  | _ => True
  end
with nvr (R : row) {struct R} : Prop :=
  match R with
  | row_Ext _ T R' => nv_no_presence_unifier T /\ nvr R'
  | row_Maybe _ P T R' => P = typ_Unit /\ nv_no_presence_unifier T /\ nvr R'
  | _ => True
  end.

(* A substitution whose images have no presence variable. *)
Definition NvS (s : sub) : Prop := (forall a, nv_no_presence_unifier (sT s a)) /\ (forall r, nvr (sR s r)).

Lemma nv_ap : forall s, NvS s ->
  (forall T, nv_no_presence_unifier T -> nv_no_presence_unifier (apT s T)) /\ (forall R, nvr R -> nvr (apR s R)).
Proof.
  intros s [Ht Hr]. unfold apT, apR. apply typ_row_mutind; simpl; try (intros; exact I); try (intros; contradiction).
  - intros A IHA B IHB [HA HB]. exact (conj (IHA HA) (IHB HB)).
  - intros R IH HR. exact (IH HR).
  - intros a _. exact (Ht a).
  - intros w B IH HB. exact (IH HB).
  - intros r _. exact (Hr r).
  - intros l T IHT R IHR [HT HR]. exact (conj (IHT HT) (IHR HR)).
  - intros l P IHP T IHT R IHR [HP [HT HR]]. subst P. exact (conj eq_refl (conj (IHT HT) (IHR HR))).
Qed.

Lemma nv_apT : forall s T, NvS s -> nv_no_presence_unifier T -> nv_no_presence_unifier (apT s T).
Proof. intros s T H1 H2. exact (proj1 (nv_ap s H1) T H2). Qed.

Lemma nv_apR : forall s R, NvS s -> nvr R -> nvr (apR s R).
Proof. intros s R H1 H2. exact (proj2 (nv_ap s H1) R H2). Qed.

Lemma NvS_sid : NvS sid.
Proof. split; [ intros a; exact I | intros r; exact I ]. Qed.

Lemma NvS_scomp : forall s2 s1, NvS s2 -> NvS s1 -> NvS (scomp s2 s1).
Proof.
  intros s2 s1 H2 [H1t H1r]. split.
  - intros a. exact (nv_apT s2 _ H2 (H1t a)).
  - intros r. exact (nv_apR s2 _ H2 (H1r r)).
Qed.

Lemma NvS_sbT : forall a T, nv_no_presence_unifier T -> NvS (sbT a T).
Proof.
  intros a T HT. split.
  - intros b. cbn [sT sbT]. destruct (Atom.eq_dec b a); [ exact HT | exact I ].
  - intros r. exact I.
Qed.

Lemma NvS_sbR : forall r R, nvr R -> NvS (sbR r R).
Proof.
  intros r R HR. split.
  - intros b. exact I.
  - intros s. cbn [sR sbR]. destruct (Atom.eq_dec s r); [ exact HR | exact I ].
Qed.

Lemma NvS_bool_sub : forall ps, NvS (bool_sub ps).
Proof.
  induction ps as [|p ps IH]; [ exact NvS_sid | ].
  cbn [bool_sub]. exact (NvS_scomp _ _ IH (NvS_sbT p typ_Bool I)).
Qed.

Lemma NvS_meet_float : forall a b, NvS (meet_float a b).
Proof.
  intros a b. unfold meet_float.
  exact (NvS_scomp _ _ (NvS_sbT b typ_Float I) (NvS_sbT a typ_Float I)).
Qed.

(* ---- the binders of the unifier ---- *)

Lemma push_sort_nvs : forall l D k n s D' n', push_sort D k l n = (s, D', n') -> NvS s.
Proof.
  induction l as [|b l IH]; intros D k n s D' n' H; cbn [push_sort] in H.
  - injection H as <- _ _. exact NvS_sid.
  - destruct (finer_b (D b) k).
    + exact (IH _ _ _ _ _ _ H).
    + destruct (finer_b k (D b)).
      * destruct (push_sort (upd D (ea n) k) k l (S n)) as [[s0 D0] n0] eqn:E.
        injection H as <- _ _. exact (NvS_scomp _ _ (IH _ _ _ _ _ _ E) (NvS_sbT b (typ_Var (ea n)) I)).
      * destruct (push_sort D k l n) as [[s0 D0] n0] eqn:E.
        injection H as <- _ _. exact (NvS_scomp _ _ (IH _ _ _ _ _ _ E) (NvS_sbT b typ_Float I)).
Qed.

Lemma push_sort_r_nvs : forall l D k n s D' n', push_sort_r D k l n = (s, D', n') -> NvS s.
Proof.
  induction l as [|q l IH]; intros D k n s D' n' H; cbn [push_sort_r] in H.
  - injection H as <- _ _. exact NvS_sid.
  - destruct (finer_b (rk_sort (drk D q)) k).
    + exact (IH _ _ _ _ _ _ H).
    + destruct (finer_b k (rk_sort (drk D q))).
      * destruct (push_sort_r (rupd D (ea n) (RK k (rk_lacks (drk D q)))) k l (S n)) as [[s0 D0] n0] eqn:E.
        injection H as <- _ _. exact (NvS_scomp _ _ (IH _ _ _ _ _ _ E) (NvS_sbR q (row_Var (ea n)) I)).
      * exact (IH _ _ _ _ _ _ H).
Qed.

Definition RS (o : option (sub * denv * nat)) : Prop :=
  match o with Some (s, _, _) => NvS s | None => True end.

Lemma RS_bind_prop0 : forall D a T n, nv_no_presence_unifier T -> RS (bind_prop0 D a T n).
Proof.
  intros D a T n HT. unfold bind_prop0. destruct (occT a T); [ exact I | ].
  destruct (push_sort D (D a) (AtomSetImpl.elements (ftv_live T)) n) as [[sp D1] n1] eqn:E1.
  destruct (push_sort_r D1 (D1 a) (AtomSetImpl.elements (frv_live T)) n1) as [[sr D2] n2] eqn:E2.
  cbv zeta. destruct (occT a (apT sr (apT sp T))); [ exact I | ].
  destruct (sat_b D2 (D2 a) (apT sr (apT sp T))); [ | exact I ].
  pose proof (push_sort_nvs _ _ _ _ _ _ _ E1) as Hp. pose proof (push_sort_r_nvs _ _ _ _ _ _ _ E2) as Hr.
  exact (NvS_scomp _ _ (NvS_sbT a _ (nv_apT sr _ Hr (nv_apT sp _ Hp HT))) (NvS_scomp _ _ Hr Hp)).
Qed.

Lemma RS_bind_prop : forall D a T n, nv_no_presence_unifier T -> RS (bind_prop D a T n).
Proof.
  intros D a T n HT. unfold bind_prop.
  destruct (bind_prop0 D a T n) as [r|] eqn:E.
  - rewrite <- E. exact (RS_bind_prop0 D a T n HT).
  - destruct (occT a T); [ exact I | ].
    destruct (forced (D a) T) as [|p ps0]; [ exact I | ].
    destruct (forallb (fun p0 => sat_b D (D p0) typ_Bool) (p :: ps0)); [ | exact I ].
    pose proof (RS_bind_prop0 D a (apT (bool_sub (p :: ps0)) T) n (nv_apT _ _ (NvS_bool_sub _) HT)) as H.
    destruct (bind_prop0 D a (apT (bool_sub (p :: ps0)) T) n) as [[[s D'] n']|]; [ | exact I ].
    exact (NvS_scomp _ _ H (NvS_bool_sub _)).
Qed.

Lemma RS_bind_row_fin : forall r R sq D0 n0, NvS sq -> nvr R -> RS (bind_row_fin r R sq D0 n0).
Proof.
  intros r R sq D0 n0 Hq HR. unfold bind_row_fin.
  destruct (push_sort D0 (rk_sort (drk D0 r)) (AtomSetImpl.elements (ftv_fld_row (apR sq R))) n0)
    as [[sp D1] n1] eqn:E1. cbv zeta.
  destruct (occR r (apR sp (apR sq R))); [ exact I | ].
  destruct (rsat_b D1 (rk_sort (drk D1 r)) (apR sp (apR sq R)) && lacks_ok (drk D1 r) (apR sp (apR sq R))); [ | exact I ].
  pose proof (push_sort_nvs _ _ _ _ _ _ _ E1) as Hp.
  exact (NvS_scomp _ _ (NvS_sbR r _ (nv_apR sp _ Hp (nv_apR sq _ Hq HR))) (NvS_scomp _ _ Hp Hq)).
Qed.

Lemma RS_bind_row_core : forall D r R n, nvr R -> RS (bind_row_core D r R n).
Proof.
  intros D r R n HR. unfold bind_row_core. destruct (occR r R); [ exact I | ].
  destruct (row_tail R) as [q|].
  - exact (RS_bind_row_fin _ _ _ _ _ (NvS_sbR q (row_Var (ea n)) I) HR).
  - exact (RS_bind_row_fin _ _ _ _ _ NvS_sid HR).
Qed.

Lemma RS_bind_row0 : forall D r R n, nvr R -> RS (bind_row0 D r R n).
Proof.
  intros D r R n HR. unfold bind_row0.
  destruct (forallb (fun p => sat_b D (D p) typ_Bool) (abs_vars (drk D r) R)); [ | exact I ].
  cbv zeta. destruct (occR r (apR (bool_sub (abs_vars (drk D r) R)) R)); [ exact I | ].
  set (R0 := apR (bool_sub (abs_vars (drk D r) R)) R).
  assert (H0 : nvr R0) by exact (nv_apR _ _ (NvS_bool_sub _) HR).
  destruct (push_sort_r D (rk_sort (drk D r)) (AtomSetImpl.elements (frv_fld_row R0)) n) as [[sr D1] n1] eqn:E1.
  pose proof (push_sort_r_nvs _ _ _ _ _ _ _ E1) as Hr.
  pose proof (RS_bind_row_core D1 r (apR sr R0) n1 (nv_apR _ _ Hr H0)) as H.
  destruct (bind_row_core D1 r (apR sr R0) n1) as [[[s D'] n']|]; [ | exact I ].
  exact (NvS_scomp _ _ H (NvS_scomp _ _ Hr (NvS_bool_sub _))).
Qed.

Lemma RS_bind_row : forall D r R n, nvr R -> RS (bind_row D r R n).
Proof.
  intros D r R n HR. unfold bind_row.
  destruct (bind_row0 D r R n) as [x|] eqn:E.
  - rewrite <- E. exact (RS_bind_row0 D r R n HR).
  - destruct (forced_row (rk_sort (drk D r)) R) as [|p ps0]; [ exact I | ].
    destruct (forallb (fun p0 => sat_b D (D p0) typ_Bool) (p :: ps0)); [ | exact I ].
    pose proof (RS_bind_row0 D r (apR (bool_sub (p :: ps0)) R) n (nv_apR _ _ (NvS_bool_sub _) HR)) as H.
    destruct (bind_row0 D r (apR (bool_sub (p :: ps0)) R) n) as [[[s D'] n']|]; [ | exact I ].
    exact (NvS_scomp _ _ H (NvS_bool_sub _)).
Qed.

(* ---- normal forms keep the entries present ---- *)

Lemma drop_abs_nv : forall R, nvr R -> nvr (drop_abs R).
Proof.
  induction R as [ | r | l T R IH | l P T R IH ]; intros H; try exact I.
  - cbn [drop_abs]. exact (conj (proj1 H) (IH (proj2 H))).
  - destruct H as (-> & HT & HR). cbn [drop_abs].
    destruct (is_abs typ_Unit && rlacks l (drop_abs R)) eqn:E.
    + exact (IH HR).
    + exact (conj eq_refl (conj HT (IH HR))).
Qed.

Lemma nf_nv : forall D, (forall T, nv_no_presence_unifier T -> nv_no_presence_unifier (nfT D T)) /\ (forall R, nvr R -> nvr (nfR D R)).
Proof.
  intros D. apply typ_row_mutind; simpl; try (intros; exact I); try (intros; contradiction).
  - intros A IHA B IHB [HA HB]. exact (conj (IHA HA) (IHB HB)).
  - intros R IH HR. exact (IH HR).
  - intros w B IH HB. exact (IH HB).
  - intros l T IHT R IHR [HT HR]. exact (conj (IHT HT) (IHR HR)).
  - intros l P IHP T IHT R IHR [HP [HT HR]]. subst P.
    destruct (is_abs typ_Unit && rlacksD D l (nfR D R)) eqn:E.
    + exact (IHR HR).
    + exact (conj eq_refl (conj (IHT HT) (IHR HR))).
Qed.

(* ---- the row rewrite ---- *)

Lemma RS_after_bool_sub : forall D r ps R0 n, nvr R0 ->
  RS (match bind_row D r R0 n with
      | Some (s, D', n') => Some (scomp s (bool_sub ps), D', n')
      | None => None
      end).
Proof.
  intros D r ps R0 n H.
  pose proof (RS_bind_row D r R0 n H) as H0.
  destruct (bind_row D r R0 n) as [[[s D'] n']|]; [ | exact I ].
  exact (NvS_scomp _ _ H0 (NvS_bool_sub _)).
Qed.

Lemma RS_bind_rowD : forall D r R n, nvr R -> RS (bind_rowD D r R n).
Proof.
  intros D r R n HR. unfold bind_rowD.
  destruct (bind_row D r R n) as [x|] eqn:E.
  - rewrite <- E. exact (RS_bind_row D r R n HR).
  - unfold bind_row_nf.
    destruct (forallb (fun p => sat_b D (D p) typ_Bool) (cut_vars D r R)); [ | exact I ].
    cbv zeta. set (DL := lack_pres_row D n (cut_vars D r R) R).
    assert (HR0 : nvr (nfR DL (apR (bool_sub (cut_vars D r R)) R)))
      by exact (proj2 (nf_nv DL) _ (nv_apR _ _ (NvS_bool_sub _) HR)).
    remember (nfR DL (apR (bool_sub (cut_vars D r R)) R)) as R0 eqn:EN. clear EN.
    destruct R0 as [| q | l T R' | l P T R'].
    + exact (RS_after_bool_sub DL r _ _ n HR0).
    + destruct (Atom.eq_dec q r) as [->|Hne]; [ exact (NvS_bool_sub _) | exact (RS_after_bool_sub DL r _ _ n HR0) ].
    + exact (RS_after_bool_sub DL r _ _ n HR0).
    + exact (RS_after_bool_sub DL r _ _ n HR0).
Qed.

Lemma RS_bind_propD : forall D a T n, nv_no_presence_unifier T -> RS (bind_propD D a T n).
Proof.
  intros D a T n HT. unfold bind_propD.
  destruct (bind_prop D a T n) as [x|] eqn:E.
  - rewrite <- E. exact (RS_bind_prop D a T n HT).
  - destruct (bind_prop_nf D a T n) as [[[s D'] n']|] eqn:E1; [ | exact I ].
    destruct (bind_prop_nf_inv _ _ _ _ _ E1) as (s1 & D1 & n1 & Ex & _ & _ & E2).
    injection Ex as Es _ _. rewrite Es.
    pose proof (RS_bind_prop (lack_pres D n (occ_pres a T) T) a
                  (nfT (lack_pres D n (occ_pres a T) T) (apT (bool_sub (occ_pres a T)) T)) n
                  (proj1 (nf_nv _) _ (nv_apT _ _ (NvS_bool_sub _) HT))) as H.
    rewrite E2 in H.
    exact (NvS_scomp _ _ H (NvS_bool_sub _)).
Qed.

Lemma rewrite_row_nv : forall l av D R n P' T' R' s0 D0 n1,
  nvr R -> rewrite_row l av D R n = Some (P', T', R', s0, D0, n1) ->
  nv_no_presence_unifier T' /\ forall sp, NvS sp -> apT sp P' = typ_Unit -> NvS (scomp sp s0) /\ nvr (apR sp R').
Proof.
  intros l av D R. revert D. induction R as [ | r | l' T R IH | l' P T R IH ]; intros D n P' T' R' s0 D0 n1 HR E.
  - cbn [rewrite_row] in E. injection E as <- <- <- <- <- <-.
    refine (conj I (fun sp Hsp Hu => _)). discriminate Hu.
  - cbn [rewrite_row] in E. destruct (AtomSetImpl.mem r av && negb (rk_lacks (drk D r) l)); [ discriminate E | ].
    destruct (rk_lacks (drk D r) l).
    + injection E as <- <- <- <- <- <-.
      refine (conj I (fun sp Hsp Hu => _)). discriminate Hu.
    + injection E as <- <- <- <- <- <-.
      refine (conj I (fun sp Hsp Hu => conj _ (proj2 Hsp _))).
      split.
      * intros a. exact (proj1 Hsp a).
      * intros q.
        change (nvr (apR sp (sR (sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2))))) q))).
        cbn [sR sbR]. destruct (Atom.eq_dec q r) as [_|_].
        -- exact (conj Hu (conj (proj1 Hsp _) (proj2 Hsp _))).
        -- exact (proj2 Hsp q).
  - destruct HR as [HT HR]. cbn [rewrite_row] in E. destruct (Nat.eqb l l').
    + injection E as <- <- <- <- <- <-.
      refine (conj HT (fun sp Hsp Hu => conj (NvS_scomp _ _ Hsp NvS_sid) (nv_apR _ _ Hsp HR))).
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate E ].
      injection E as <- <- <- <- <- <-.
      destruct (IH D n P0 T0 R3 s D1 n2 HR E1) as [HT0 K].
      refine (conj HT0 (fun sp Hsp Hu => _)). destruct (K sp Hsp Hu) as [K1 K2]. refine (conj K1 _).
      cbn [apR ap_row]. refine (conj _ K2). change (nv_no_presence_unifier (apT sp (apT s T))). rewrite apT_comp. exact (nv_apT _ _ K1 HT).
  - destruct HR as (-> & HT & HR). cbn [rewrite_row] in E. destruct (Nat.eqb l l').
    + injection E as <- <- <- <- <- <-.
      refine (conj HT (fun sp Hsp Hu => conj (NvS_scomp _ _ Hsp NvS_sid) (nv_apR _ _ Hsp HR))).
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate E ].
      injection E as <- <- <- <- <- <-.
      destruct (IH D n P0 T0 R3 s D1 n2 HR E1) as [HT0 K].
      refine (conj HT0 (fun sp Hsp Hu => _)). destruct (K sp Hsp Hu) as [K1 K2]. refine (conj K1 _).
      cbn [apR ap_row]. refine (conj _ (conj _ K2)).
      * reflexivity.
      * change (nv_no_presence_unifier (apT sp (apT s T))). rewrite apT_comp. exact (nv_apT _ _ K1 HT).
Qed.

(* ---- a presence variable bound to [Unit] ---- *)

Lemma elements_empty : AtomSetImpl.elements AtomSetImpl.empty = nil.
Proof.
  destruct (AtomSetImpl.elements AtomSetImpl.empty) as [|x l] eqn:E; [ reflexivity | ].
  exfalso. assert (Hin : x `in` AtomSetImpl.empty).
  { apply AtomSetFacts.elements_iff. rewrite E. apply SetoidList.InA_cons_hd. reflexivity. }
  revert Hin. fsetdec.
Qed.

Lemma occT_unit : forall a, occT a typ_Unit = false.
Proof. intros a. unfold occT. cbn [ftv_typ lcb]. rewrite AtomSetFacts.empty_b. reflexivity. Qed.

Lemma bind_prop_unit : forall D p n sp D' n',
  bind_prop D p typ_Unit n = Some (sp, D', n') -> apT sp (typ_Var p) = typ_Unit.
Proof.
  intros D p n sp D' n' H. unfold bind_prop, bind_prop0 in H.
  rewrite occT_unit in H. cbn [ftv_live frv_live] in H. rewrite elements_empty in H.
  cbn [push_sort push_sort_r apT ap_typ] in H. rewrite occT_unit in H.
  destruct (sat_b D (D p) typ_Unit).
  - injection H as <- _ _. cbn. destruct (Atom.eq_dec p p) as [_|C]; [ reflexivity | contradiction ].
  - cbn [forced] in H. discriminate H.
Qed.

Lemma bind_propD_unit_eq : forall D a n, bind_propD D a typ_Unit n = bind_prop D a typ_Unit n.
Proof.
  intros D a n. unfold bind_propD.
  destruct (bind_prop D a typ_Unit n) as [x|]; reflexivity.
Qed.

(* The presence of the rewritten entry, unified with [Unit], is [Unit] under the unifier's result. *)
Lemma unify_pres_unit : forall P', (P' = typ_Bool \/ P' = typ_Unit \/ exists p, P' = typ_Var p) ->
  (forall f D n sp D' n', unify_t f D typ_Unit P' n = Some (sp, D', n') -> apT sp P' = typ_Unit) /\
  (forall f D n sp D' n', unify_tD f D typ_Unit P' n = Some (sp, D', n') -> apT sp P' = typ_Unit).
Proof.
  intros P' [-> | [-> | (p & ->)]]; split; intros [|f] D n sp D' n' H; cbn [unify_t unify_tD] in H;
    try discriminate H.
  - injection H as <- _ _. reflexivity.
  - injection H as <- _ _. reflexivity.
  - exact (bind_prop_unit _ _ _ _ _ _ H).
  - rewrite bind_propD_unit_eq in H. exact (bind_prop_unit _ _ _ _ _ _ H).
Qed.

Lemma rewrite_row_pres : forall l av D R n P' T' R' s0 D0 n1,
  nvr R -> rewrite_row l av D R n = Some (P', T', R', s0, D0, n1) ->
  P' = typ_Bool \/ P' = typ_Unit \/ exists p, P' = typ_Var p.
Proof.
  intros l av D R. revert D. induction R as [ | r | l' T R IH | l' P T R IH ]; intros D n P' T' R' s0 D0 n1 HR E.
  - cbn [rewrite_row] in E. injection E as <- _ _ _ _ _. left. reflexivity.
  - cbn [rewrite_row] in E. destruct (AtomSetImpl.mem r av && negb (rk_lacks (drk D r) l)); [ discriminate E | ].
    destruct (rk_lacks (drk D r) l); injection E as <- _ _ _ _ _.
    + left. reflexivity.
    + right. right. exists (ea n). reflexivity.
  - destruct HR as [HT HR]. cbn [rewrite_row] in E. destruct (Nat.eqb l l').
    + injection E as <- _ _ _ _ _. right. left. reflexivity.
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate E ].
      injection E as <- _ _ _ _ _. exact (IH D n _ _ _ _ _ _ HR E1).
  - destruct HR as (-> & HT & HR). cbn [rewrite_row] in E. destruct (Nat.eqb l l').
    + injection E as <- _ _ _ _ _. right. left. reflexivity.
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate E ].
      injection E as <- _ _ _ _ _. exact (IH D n _ _ _ _ _ _ HR E1).
Qed.

(* ---- the arm of the row unifier that rewrites the second row ---- *)

Lemma arm_r_core : forall f D av l T R1' R2 n,
  (forall D T1 T2 n, nv_no_presence_unifier T1 -> nv_no_presence_unifier T2 -> RS (unify_t f D T1 T2 n)) ->
  (forall D R1 R2 n, nvr R1 -> nvr R2 -> RS (unify_r f D R1 R2 n)) ->
  nv_no_presence_unifier T -> nvr R1' -> nvr R2 ->
  RS (match rewrite_rowD l av D R1' R2 n with
      | None => None
      | Some (P', T', R2', s0, D0, n1) =>
          match unify_t f D0 (apT s0 typ_Unit) P' n1 with
          | None => None
          | Some (sp, D1, n2) =>
              match unify_t f D1 (apT sp (apT s0 T)) (apT sp T') n2 with
              | None => None
              | Some (s1, D2, n3) =>
                  match unify_r f D2 (drop_abs (apR s1 (apR sp (apR s0 R1')))) (drop_abs (apR s1 (apR sp R2'))) n3 with
                  | None => None
                  | Some (s2, D3, n4) => Some (scomp s2 (scomp s1 (scomp sp s0)), D3, n4)
                  end
              end
          end
      end).
Proof.
  intros f D av l T R1' R2 n IHt IHr HT HR1 HR2.
  destruct (rewrite_rowD l av D R1' R2 n) as [[[[[[P' T'] R2'] s0] D0] n1]|] eqn:ED; [ | exact I ].
  destruct (rewrite_rowD_inv _ _ _ _ _ _ _ _ _ _ _ _ ED) as (D0r & E & _).
  destruct (rewrite_row_nv _ _ _ _ _ _ _ _ _ _ _ HR2 E) as [HT' K].
  pose proof (rewrite_row_pres _ _ _ _ _ _ _ _ _ _ _ HR2 E) as Hp.
  assert (HP' : nv_no_presence_unifier P') by (destruct Hp as [-> | [-> | (p & ->)]]; exact I).
  destruct (unify_t f D0 (apT s0 typ_Unit) P' n1) as [[[sp D1] n2]|] eqn:E1; [ | exact I ].
  pose proof (IHt D0 (apT s0 typ_Unit) P' n1 I HP') as Hsp. rewrite E1 in Hsp. cbn in Hsp.
  destruct (K sp Hsp (proj1 (unify_pres_unit P' Hp) _ _ _ _ _ _ E1)) as [K1 K2].
  assert (HA : nv_no_presence_unifier (apT sp (apT s0 T))) by (rewrite apT_comp; exact (nv_apT _ _ K1 HT)).
  destruct (unify_t f D1 (apT sp (apT s0 T)) (apT sp T') n2) as [[[s1 D2] n3]|] eqn:E2; [ | exact I ].
  pose proof (IHt D1 _ _ n2 HA (nv_apT _ _ Hsp HT')) as Hs1. rewrite E2 in Hs1. cbn in Hs1.
  assert (HB : nvr (apR sp (apR s0 R1'))) by (rewrite apR_comp; exact (nv_apR _ _ K1 HR1)).
  pose proof (IHr D2 (drop_abs (apR s1 (apR sp (apR s0 R1')))) (drop_abs (apR s1 (apR sp R2'))) n3
                (drop_abs_nv _ (nv_apR _ _ Hs1 HB)) (drop_abs_nv _ (nv_apR _ _ Hs1 K2))) as Hs2.
  destruct (unify_r f D2 (drop_abs (apR s1 (apR sp (apR s0 R1')))) (drop_abs (apR s1 (apR sp R2'))) n3)
    as [[[s2 D3] n4]|] eqn:E3; [ | exact I ].
  cbn in Hs2 |- *. exact (NvS_scomp _ _ Hs2 (NvS_scomp _ _ Hs1 K1)).
Qed.

Lemma arm_rD_core : forall f D av l T R1' R2 n,
  (forall D T1 T2 n, nv_no_presence_unifier T1 -> nv_no_presence_unifier T2 -> RS (unify_tD f D T1 T2 n)) ->
  (forall D R1 R2 n, nvr R1 -> nvr R2 -> RS (unify_rD f D R1 R2 n)) ->
  nv_no_presence_unifier T -> nvr R1' -> nvr R2 ->
  RS (match rewrite_rowD l av D R1' R2 n with
      | None => None
      | Some (P', T', R2', s0, D0, n1) =>
          match unify_tD f D0 (apT s0 typ_Unit) P' n1 with
          | None => None
          | Some (sp, D1, n2) =>
              match unify_tD f D1 (nfT D1 (apT sp (apT s0 T))) (nfT D1 (apT sp T')) n2 with
              | None =>
                  match absent_clash D1 n2 l (apT sp (apT s0 typ_Unit)) (apT sp (apT s0 T)) (apT sp T')
                          (apR sp (apR s0 R1')) (apR sp R2') with
                  | None => None
                  | Some (ps, D1') =>
                      match unify_rD f D1' (nfR D1' (apR (bool_sub ps) (apR sp (apR s0 R1'))))
                              (nfR D1' (apR (bool_sub ps) (apR sp R2'))) n2 with
                      | None => None
                      | Some (s2, D3, n4) =>
                          Some (scomp s2 (scomp (bool_sub ps) (scomp sp s0)), D3, n4)
                      end
                  end
              | Some (s1, D2, n3) =>
                  match unify_rD f D2 (nfR D2 (apR s1 (apR sp (apR s0 R1')))) (nfR D2 (apR s1 (apR sp R2'))) n3 with
                  | None => None
                  | Some (s2, D3, n4) => Some (scomp s2 (scomp s1 (scomp sp s0)), D3, n4)
                  end
              end
          end
      end).
Proof.
  intros f D av l T R1' R2 n IHt IHr HT HR1 HR2.
  destruct (rewrite_rowD l av D R1' R2 n) as [[[[[[P' T'] R2'] s0] D0] n1]|] eqn:ED; [ | exact I ].
  destruct (rewrite_rowD_inv _ _ _ _ _ _ _ _ _ _ _ _ ED) as (D0r & E & _).
  destruct (rewrite_row_nv _ _ _ _ _ _ _ _ _ _ _ HR2 E) as [HT' K].
  pose proof (rewrite_row_pres _ _ _ _ _ _ _ _ _ _ _ HR2 E) as Hp.
  assert (HP' : nv_no_presence_unifier P') by (destruct Hp as [-> | [-> | (p & ->)]]; exact I).
  destruct (unify_tD f D0 (apT s0 typ_Unit) P' n1) as [[[sp D1] n2]|] eqn:E1; [ | exact I ].
  pose proof (IHt D0 (apT s0 typ_Unit) P' n1 I HP') as Hsp. rewrite E1 in Hsp. cbn in Hsp.
  destruct (K sp Hsp (proj2 (unify_pres_unit P' Hp) _ _ _ _ _ _ E1)) as [K1 K2].
  assert (HA : nv_no_presence_unifier (apT sp (apT s0 T))) by (rewrite apT_comp; exact (nv_apT _ _ K1 HT)).
  destruct (unify_tD f D1 (nfT D1 (apT sp (apT s0 T))) (nfT D1 (apT sp T')) n2) as [[[s1 D2] n3]|] eqn:E2.
  - pose proof (IHt D1 _ _ n2 (proj1 (nf_nv D1) _ HA) (proj1 (nf_nv D1) _ (nv_apT _ _ Hsp HT'))) as Hs1.
    rewrite E2 in Hs1. cbn in Hs1.
    assert (HB : nvr (apR sp (apR s0 R1'))) by (rewrite apR_comp; exact (nv_apR _ _ K1 HR1)).
    pose proof (IHr D2 (nfR D2 (apR s1 (apR sp (apR s0 R1')))) (nfR D2 (apR s1 (apR sp R2'))) n3
                  (proj2 (nf_nv D2) _ (nv_apR _ _ Hs1 HB)) (proj2 (nf_nv D2) _ (nv_apR _ _ Hs1 K2))) as Hs2.
    destruct (unify_rD f D2 (nfR D2 (apR s1 (apR sp (apR s0 R1')))) (nfR D2 (apR s1 (apR sp R2'))) n3)
      as [[[s2 D3] n4]|] eqn:E3; [ | exact I ].
    cbn in Hs2 |- *. exact (NvS_scomp _ _ Hs2 (NvS_scomp _ _ Hs1 K1)).
  - cbn [apT ap_typ absent_clash]. exact I.
Qed.

Theorem unify_nv_aux : forall f,
  (forall D T1 T2 n, nv_no_presence_unifier T1 -> nv_no_presence_unifier T2 -> RS (unify_t f D T1 T2 n)) /\
  (forall D R1 R2 n, nvr R1 -> nvr R2 -> RS (unify_r f D R1 R2 n)) /\
  (forall D T1 T2 n, nv_no_presence_unifier T1 -> nv_no_presence_unifier T2 -> RS (unify_tD f D T1 T2 n)) /\
  (forall D R1 R2 n, nvr R1 -> nvr R2 -> RS (unify_rD f D R1 R2 n)).
Proof.
  induction f as [|f IH].
  - repeat split; intros; exact I.
  - destruct IH as (IT & IR & ITD & IRD). refine (conj _ (conj _ (conj _ _))).
    + intros D T1 T2 n H1 H2. cbn [unify_t].
      destruct T1 as [ | | | | | A B | R | a | i | B | w A ]; destruct T2 as [ | | | | | A' B' | R' | b | j | B' | w' A' ].
      all: try exact I.
      all: try exact NvS_sid.
      all: try exact (RS_bind_prop _ _ _ _ H2).
      all: try exact (RS_bind_prop _ _ _ _ H1).
      * destruct H1 as [HA HB], H2 as [HA' HB'].
        pose proof (IT D A A' n HA HA') as H0.
        destruct (unify_t f D A A' n) as [[[s1 D1] n1]|] eqn:E1; [ | exact I ]. cbn in H0.
        pose proof (IT D1 (apT s1 B) (apT s1 B') n1 (nv_apT _ _ H0 HB) (nv_apT _ _ H0 HB')) as H3.
        destruct (unify_t f D1 (apT s1 B) (apT s1 B') n1) as [[[s2 D2] n2]|] eqn:E2; [ | exact I ].
        cbn in H3 |- *. exact (NvS_scomp _ _ H3 H0).
      * exact (IR D _ _ n (drop_abs_nv _ H1) (drop_abs_nv _ H2)).
      * destruct (Atom.eq_dec a b); [ exact NvS_sid | ].
        destruct (finer_b (D b) (D a)); [ exact (NvS_sbT a (typ_Var b) I) | ].
        destruct (finer_b (D a) (D b)); [ exact (NvS_sbT b (typ_Var a) I) | exact (NvS_meet_float _ _) ].
      * destruct (gdecl_eq_dec w w'); [ exact (IT D A A' n H1 H2) | exact I ].
    + intros D R1 R2 n H1 H2. cbn [unify_r].
      destruct R1 as [ | r | l1 T1 R1' | l1 P1 T1 R1' ]; destruct R2 as [ | s | l2 T2 R2' | l2 P2 T2 R2' ];
        cbn [row_head].
      all: try exact I.
      all: try exact NvS_sid.
      all: try exact (RS_bind_row _ _ _ _ H2).
      all: try exact (RS_bind_row _ _ _ _ H1).
      1: exact (IR D _ _ n H2 H1).
      1: (destruct (Atom.eq_dec r s); [ exact NvS_sid | exact (RS_bind_row D r (row_Var s) n I) ]).
      1-3: eapply (arm_r_core f D _ l1 T1 R1' _ n IT IR (proj1 H1) (proj2 H1) H2).
      1-3: (destruct H1 as (-> & HT1 & H1'); eapply (arm_r_core f D _ l1 T1 R1' _ n IT IR HT1 H1' H2)).
    + intros D T1 T2 n H1 H2. cbn [unify_tD].
      destruct T1 as [ | | | | | A B | R | a | i | B | w A ]; destruct T2 as [ | | | | | A' B' | R' | b | j | B' | w' A' ].
      all: try exact I.
      all: try exact NvS_sid.
      all: try exact (RS_bind_propD _ _ _ _ H2).
      all: try exact (RS_bind_propD _ _ _ _ H1).
      * destruct H1 as [HA HB], H2 as [HA' HB'].
        pose proof (ITD D A A' n HA HA') as H0.
        destruct (unify_tD f D A A' n) as [[[s1 D1] n1]|] eqn:E1; [ | exact I ]. cbn in H0.
        pose proof (ITD D1 (apT s1 B) (apT s1 B') n1 (nv_apT _ _ H0 HB) (nv_apT _ _ H0 HB')) as H3.
        destruct (unify_tD f D1 (apT s1 B) (apT s1 B') n1) as [[[s2 D2] n2]|] eqn:E2; [ | exact I ].
        cbn in H3 |- *. exact (NvS_scomp _ _ H3 H0).
      * exact (IRD D _ _ n (proj2 (nf_nv D) _ H1) (proj2 (nf_nv D) _ H2)).
      * destruct (Atom.eq_dec a b); [ exact NvS_sid | ].
        destruct (finer_b (D b) (D a)); [ exact (NvS_sbT a (typ_Var b) I) | ].
        destruct (finer_b (D a) (D b)); [ exact (NvS_sbT b (typ_Var a) I) | exact (NvS_meet_float _ _) ].
      * destruct (gdecl_eq_dec w w'); [ exact (ITD D A A' n H1 H2) | exact I ].
    + intros D R1 R2 n H1 H2. cbn [unify_rD].
      destruct R1 as [ | r | l1 T1 R1' | l1 P1 T1 R1' ]; destruct R2 as [ | s | l2 T2 R2' | l2 P2 T2 R2' ];
        cbn [row_head].
      all: try exact I.
      all: try exact NvS_sid.
      all: try exact (RS_bind_rowD _ _ _ _ H2).
      all: try exact (RS_bind_rowD _ _ _ _ H1).
      1: exact (IRD D _ _ n H2 H1).
      1: (destruct (Atom.eq_dec r s); [ exact NvS_sid | exact (RS_bind_rowD D r (row_Var s) n I) ]).
      1-3: (cbn [absent_front]; eapply (arm_rD_core f D _ l1 T1 R1' _ n ITD IRD (proj1 H1) (proj2 H1) H2)).
      1-3: (destruct H1 as (-> & HT1 & H1'); cbn [absent_front is_abs]; eapply (arm_rD_core f D _ l1 T1 R1' _ n ITD IRD HT1 H1' H2)).
Qed.

Theorem unify_t_nv : forall f D T1 T2 n s D' n', nv_no_presence_unifier T1 -> nv_no_presence_unifier T2 ->
  unify_t f D T1 T2 n = Some (s, D', n') -> NvS s.
Proof.
  intros f D T1 T2 n s D' n' H1 H2 E. pose proof (proj1 (unify_nv_aux f) D T1 T2 n H1 H2) as H.
  rewrite E in H. exact H.
Qed.

Theorem unify_tD_nv : forall f D T1 T2 n s D' n', nv_no_presence_unifier T1 -> nv_no_presence_unifier T2 ->
  unify_tD f D T1 T2 n = Some (s, D', n') -> NvS s.
Proof.
  intros f D T1 T2 n s D' n' H1 H2 E. pose proof (proj1 (proj2 (proj2 (unify_nv_aux f))) D T1 T2 n H1 H2) as H.
  rewrite E in H. exact H.
Qed.

(* ---- the context and the instance of a scheme ---- *)

(* The bodies of the context have no presence variable. *)
Definition GNvP (G : ctx) : Prop := Forall (fun b => nv_no_presence_unifier (s_body (snd b))) G.

Lemma GNvP_nil : GNvP nil.
Proof. constructor. Qed.

Lemma GNvP_cons : forall x sc G, nv_no_presence_unifier (s_body sc) -> GNvP G -> GNvP ((x ~ sc) ++ G).
Proof. intros x sc G H1 H2. constructor; [ exact H1 | exact H2 ]. Qed.

Lemma GNvP_apC : forall s G, NvS s -> GNvP G -> GNvP (apC s G).
Proof.
  intros s G Hs H. induction H as [|b G Hb _ IH]; constructor.
  - exact (nv_apT s _ Hs Hb).
  - exact IH.
Qed.

Lemma GNvP_lookup : forall G x sc, GNvP G -> lookup x G = Some sc -> nv_no_presence_unifier (s_body sc).
Proof.
  intros G x sc H. induction H as [|[y s0] G Hb _ IH]; intros Hl; [ discriminate Hl | ].
  cbn [lookup] in Hl. destruct (Atom.eq_dec x y) as [_|_].
  - injection Hl as Hl. subst s0. exact Hb.
  - exact (IH Hl).
Qed.

Lemma NvS_inst_sub : forall sc n, NvS (inst_sub sc n).
Proof.
  intros sc n. split.
  - intros a. cbn [inst_sub sT]. destruct (in_dec Atom.eq_dec a (AtomSetImpl.elements (s_tq sc))); exact I.
  - intros r. cbn [inst_sub sR]. destruct (in_dec Atom.eq_dec r (AtomSetImpl.elements (s_rq sc))); exact I.
Qed.

(* A type without presence variables has no entry whose presence is a quantified atom, so a use
   of a scheme with such a body holds no equation. *)
Lemma nv_NoPres : forall ps T, nv_no_presence_unifier T -> NoPres ps T.
Proof.
  intros ps T H a _. revert T H.
  refine (proj1 (_ : (forall T, nv_no_presence_unifier T -> ~ qprT a T) /\ (forall R, nvr R -> ~ qprR a R))).
  apply typ_row_mutind; cbn [nv_no_presence_unifier nvr qprT qprR]; try (intros; intro F; contradiction).
  - intros A IHA B IHB [HA HB] [Q|Q]; [ exact (IHA HA Q) | exact (IHB HB Q) ].
  - intros R IH HR Q. exact (IH HR Q).
  - intros w B IH HB Q. exact (IH HB Q).
  - intros l T IHT R IHR [HT HR] [Q|Q]; [ exact (IHT HT Q) | exact (IHR HR Q) ].
  - intros l P IHP T IHT R IHR [-> [HT HR]] [Q|[Q|Q]]; [ discriminate Q | exact (IHT HT Q) | exact (IHR HR Q) ].
Qed.
