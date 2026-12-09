(* Completeness of algorithm W, stage 7.8cy: FieldClass's step condition at the leaves
   (docs/design/phase7-proof-plan.md, 7.8cw and 7.8cx).

   A leaf binds one variable and otherwise renames atoms, sends presences to [Bool] or type
   atoms to [Float].  None of that renames a presence atom to another variable, so the class
   map after the leaf is the old one read through the step ([FcLeaf], which gives [FcStepW]
   at [fun b => apT s (C b)]).  The bound atom's image is the step's image of the bound type
   ([fc_img]), which has FieldClass because the bound type does.  [FcLeaf_comp] composes a
   prefix step ([bool_sub], a row renaming) with a leaf.  The rewrite onto a fresh tail is the
   one step whose class map is not the old one's image: the fresh presence takes the fresh
   field as its class ([fc_rewrite_row]).

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatRowNf.
Require Import Goat.GoatConv.
Require Import Goat.GoatSubst.
Require Import Goat.GoatSound.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteBindN.
Require Import Goat.GoatLoopsSimSub.
Require Import Goat.GoatLoopsPkg.
Require Import Goat.GoatCompleteFsE.
Require Import Goat.GoatCompleteFcStep.
Require Import Stdlib.micromega.Lia.

Definition FcLeaf (PA : atom -> Prop) (C : atom -> typ) (s : sub) (D' : denv) : Prop :=
  (forall y b, PA y -> sT s y = typ_Var b -> b = y) /\
  (forall q, FcR D' (fun b => apT s (C b)) (sR s q)) /\
  (forall x, ~ PA x -> FcT D' (fun b => apT s (C b)) (sT s x)).

Lemma FcLeaf_W : forall PA C s D' n, FcLeaf PA C s D' -> FcStepW PA n C s D' (fun b => apT s (C b)).
Proof.
  intros PA C s D' n (Hp & Hq & Hx). refine (conj _ (conj (fun q _ => Hq q) (fun x _ Px => Hx x Px))).
  intros a b _ Pa Eb. rewrite (Hp a b Pa Eb). apply teqD_refl.
Qed.

Lemma FcT_ext : forall (D : denv) C C', (forall b, teqD D (C b) (C' b)) ->
  (forall T, FcT D C T -> FcT D C' T) /\ (forall R, FcR D C R -> FcR D C' R).
Proof.
  intros D C C' H. apply typ_row_mutind; cbn [FcT FcR]; try (intros; exact I).
  - intros A IHA B IHB [FA FB]. exact (conj (IHA FA) (IHB FB)).
  - intros R IH F. exact (IH F).
  - intros w A IH F. exact (IH F).
  - intros l T IHT R IHR [FT FR]. exact (conj (IHT FT) (IHR FR)).
  - intros l P _ T IHT R IHR (FP & FT & FR). refine (conj _ (conj (IHT FT) (IHR FR))).
    intros a Ea. exact (teqD_trans _ _ _ _ (FP a Ea) (H a)).
Qed.

(* A step that renames no presence atom carries FieldClass to the old class map's image. *)
Lemma fc_img : forall (D D' : denv) C s PA Ot Or, rkres D D' (sR s) ->
  (forall y b, Ot y -> PA y -> sT s y = typ_Var b -> b = y) ->
  (forall x, Ot x -> ~ PA x -> FcT D' (fun b => apT s (C b)) (sT s x)) ->
  (forall q, Or q -> FcR D' (fun b => apT s (C b)) (sR s q)) ->
  (forall T, Pos PA T -> atOT Ot Or T -> FcT D C T -> FcT D' (fun b => apT s (C b)) (apT s T)) /\
  (forall R, PosR PA R -> atOR Ot Or R -> FcR D C R -> FcR D' (fun b => apT s (C b)) (apR s R)).
Proof.
  intros D D' C s PA Ot Or Hk Hp Hx Hq. apply (FcT_apO D D' C _ s Ot Or PA Hk).
  refine (conj _ (conj Hq Hx)). intros a b Oa Pa Eb. rewrite (Hp a b Oa Pa Eb). apply teqD_refl.
Qed.

Lemma atO_all : (forall T, atOT (fun _ => True) (fun _ => True) T) /\ (forall R, atOR (fun _ => True) (fun _ => True) R).
Proof. split; intros; split; intros; exact I. Qed.

Lemma atO_self : (forall T, atOT (fun x => x `in` ftv_typ T) (fun q => q `in` frv_typ T) T) /\
  (forall R, atOR (fun x => x `in` ftv_row R) (fun q => q `in` frv_row R) R).
Proof. split; intros; split; intros; assumption. Qed.

Lemma FcLeaf_comp : forall PA C u (D1 D' : denv) s,
  FcLeaf PA C u D1 -> FcLeaf PA (fun b => apT u (C b)) s D' -> rkres D1 D' (sR s) ->
  (forall x, ~ PA x -> Pos PA (sT u x)) -> (forall q, PosR PA (sR u q)) ->
  FcLeaf PA C (scomp s u) D'.
Proof.
  intros PA C u D1 D' s (Up & Uq & Ux) (Sp & Sq & Sx) Hk Px Pq.
  assert (Ex : forall b, teqD D' (apT s (apT u (C b))) (apT (scomp s u) (C b)))
    by (intros b; rewrite apT_comp; apply teqD_refl).
  pose proof (FcT_ext D' _ _ Ex) as [ET ER].
  pose proof (fc_img D1 D' (fun b => apT u (C b)) s PA (fun _ => True) (fun _ => True) Hk
                (fun y b _ => Sp y b) (fun x _ => Sx x) (fun q _ => Sq q)) as [FT FR].
  refine (conj _ (conj _ _)).
  - intros y b Py Eb. change (apT s (sT u y) = typ_Var b) in Eb.
    destruct (apT_var_inv s _ b Eb) as (c & Ec & Es). rewrite (Up y c Py Ec) in Es. exact (Sp y b Py Es).
  - intros q. change (FcR D' (fun b => apT (scomp s u) (C b)) (apR s (sR u q))).
    exact (ER _ (FR _ (Pq q) (proj2 atO_all _) (Uq q))).
  - intros x Px'. change (FcT D' (fun b => apT (scomp s u) (C b)) (apT s (sT u x))).
    exact (ET _ (FT _ (Px x Px') (proj1 atO_all _) (Ux x Px'))).
Qed.

Lemma FcLeaf_bool : forall PA C ps (D : denv), FcLeaf PA C (bool_sub ps) D.
Proof.
  intros PA C ps D. refine (conj _ (conj _ _)).
  - intros y b _ Eb. destruct (bool_sub_T_cases ps y) as [E|E]; rewrite E in Eb;
      [ injection Eb as <-; reflexivity | discriminate Eb ].
  - intros q. rewrite bool_sub_R. exact I.
  - intros x _. destruct (bool_sub_T_cases ps x) as [E|E]; rewrite E; exact I.
Qed.

Lemma Pos_bool : forall PA ps, (forall x, ~ PA x -> Pos PA (sT (bool_sub ps) x)) /\
  (forall q, PosR PA (sR (bool_sub ps) q)).
Proof.
  intros PA ps. split; [ intros x Hx | intros q; rewrite bool_sub_R; exact I ].
  destruct (bool_sub_T_cases ps x) as [E|E]; rewrite E; [ exact Hx | exact I ].
Qed.

Lemma Pos_bool_ap : forall PA ps, (forall T, Pos PA T -> Pos PA (apT (bool_sub ps) T)) /\
  (forall R, PosR PA R -> PosR PA (apR (bool_sub ps) R)).
Proof.
  intros PA ps. unfold Pos, PosR. apply tok_ap.
  - intros x Hx. exact (proj1 (Pos_bool PA ps) x Hx).
  - intros q _. exact (proj2 (Pos_bool PA ps) q).
  - intros p Hp. destruct (bool_sub_T_cases ps p) as [E|E]; rewrite E; [ exact Hp | exact I ].
Qed.

Lemma pf_bool_ap : forall ps, (forall T, pf T -> pf (apT (bool_sub ps) T)) /\
  (forall R, prf R -> prf (apR (bool_sub ps) R)).
Proof.
  intros ps. split; intros X H; [ apply (proj1 (pf_ap _)) | apply (proj2 (pf_ap _)) ]; try exact H;
    try (intros q _; rewrite bool_sub_R; exact I);
    intros x _; destruct (bool_sub_T_cases ps x) as [E|E]; rewrite E; exact I.
Qed.

(* FieldClass read through [bool_sub ps], at an environment [D1] that records more lacks,
   in normal form there. *)
Lemma fc_bool0 : forall (D D1 : denv) C PA ps, rkres D D1 idr ->
  (forall T, Pos PA T -> FcT D C T -> FcT D1 (fun b => apT (bool_sub ps) (C b)) (apT (bool_sub ps) T)) /\
  (forall R, PosR PA R -> FcR D C R -> FcR D1 (fun b => apT (bool_sub ps) (C b)) (apR (bool_sub ps) R)).
Proof.
  intros D D1 C PA ps Hk.
  assert (Hk' : rkres D D1 (sR (bool_sub ps))) by (intros r; rewrite bool_sub_R; exact (Hk r)).
  destruct (FcLeaf_bool PA C ps D1) as (Bp & Bq & Bx).
  pose proof (fc_img D D1 C (bool_sub ps) PA (fun _ => True) (fun _ => True) Hk'
                (fun y b _ => Bp y b) (fun x _ => Bx x) (fun q _ => Bq q)) as [FT FR].
  split; [ intros T O F; exact (FT T O (proj1 atO_all T) F) | intros R O F; exact (FR R O (proj2 atO_all R) F) ].
Qed.

Lemma fc_bool : forall (D D1 : denv) C PA ps, rkres D D1 idr ->
  (forall T, Pos PA T -> FcT D C T -> FcT D1 (fun b => apT (bool_sub ps) (C b)) (nfT D1 (apT (bool_sub ps) T))) /\
  (forall R, PosR PA R -> FcR D C R -> FcR D1 (fun b => apT (bool_sub ps) (C b)) (nfR D1 (apR (bool_sub ps) R))).
Proof.
  intros D D1 C PA ps Hk.
  assert (Hk' : rkres D D1 (sR (bool_sub ps))) by (intros r; rewrite bool_sub_R; exact (Hk r)).
  destruct (FcLeaf_bool PA C ps D1) as (Bp & Bq & Bx).
  pose proof (fc_img D D1 C (bool_sub ps) PA (fun _ => True) (fun _ => True) Hk'
                (fun y b _ => Bp y b) (fun x _ => Bx x) (fun q _ => Bq q)) as [FT FR].
  split; [ intros T O F | intros R O F ];
    [ apply (proj1 (FcT_nf D1 _)), FT | apply (proj2 (FcT_nf D1 _)), FR ]; try assumption;
    first [ exact (proj1 atO_all _) | exact (proj2 atO_all _) ].
Qed.

Lemma push_sort_shape : forall l D k n s D' n', push_sort D k l n = (s, D', n') ->
  (forall r, sR s r = row_Var r) /\ (forall y, ~ In y l -> sT s y = typ_Var y) /\
  (forall y, sT s y = typ_Var y \/ (exists m, n <= m /\ sT s y = typ_Var (ea m)) \/ sT s y = typ_Float).
Proof.
  induction l as [|b l IH]; intros D k n s D' n' H; cbn [push_sort] in H.
  - injection H as <- _ _. refine (conj (fun _ => eq_refl) (conj (fun _ _ => eq_refl) (fun _ => or_introl eq_refl))).
  - destruct (finer_b (D b) k).
    + destruct (IH _ _ _ _ _ _ H) as (Hr & Hf & Hs).
      exact (conj Hr (conj (fun y Hy => Hf y (fun C => Hy (or_intror C))) Hs)).
    + destruct (finer_b k (D b)).
      * destruct (push_sort (upd D (ea n) k) k l (S n)) as [[s1 D1] n1] eqn:E. injection H as <- _ _.
        destruct (IH _ _ _ _ _ _ E) as (Hr & Hf & Hs).
        assert (Ey : forall y, sT (scomp s1 (sbT b (typ_Var (ea n)))) y =
                               if Atom.eq_dec y b then sT s1 (ea n) else sT s1 y).
        { intros y. change (apT s1 (sT (sbT b (typ_Var (ea n))) y) = if Atom.eq_dec y b then sT s1 (ea n) else sT s1 y).
          unfold sbT. cbn [sT]. destruct (Atom.eq_dec y b); reflexivity. }
        refine (conj _ (conj _ _)).
        -- intros r. change (apR s1 (row_Var r) = row_Var r). exact (Hr r).
        -- intros y Hy. rewrite Ey. destruct (Atom.eq_dec y b) as [->|_]; [ exfalso; exact (Hy (or_introl eq_refl)) | ].
           exact (Hf y (fun C => Hy (or_intror C))).
        -- intros y. rewrite Ey. destruct (Atom.eq_dec y b) as [_|_].
           ++ destruct (Hs (ea n)) as [E1|[(m & Hm & E1)|E1]]; rewrite E1;
                [ right; left; exists n; split; [ lia | reflexivity ] | right; left; exists m; split; [ lia | reflexivity ]
                | right; right; reflexivity ].
           ++ destruct (Hs y) as [E1|[(m & Hm & E1)|E1]]; rewrite E1;
                [ left; reflexivity | right; left; exists m; split; [ lia | reflexivity ] | right; right; reflexivity ].
      * destruct (push_sort D k l n) as [[s1 D1] n1] eqn:E. injection H as <- _ _.
        destruct (IH _ _ _ _ _ _ E) as (Hr & Hf & Hs).
        assert (Ey : forall y, sT (scomp s1 (sbT b typ_Float)) y =
                               if Atom.eq_dec y b then typ_Float else sT s1 y).
        { intros y. change (apT s1 (sT (sbT b typ_Float) y) = if Atom.eq_dec y b then typ_Float else sT s1 y).
          unfold sbT. cbn [sT]. destruct (Atom.eq_dec y b); reflexivity. }
        refine (conj _ (conj _ _)).
        -- intros r. change (apR s1 (row_Var r) = row_Var r). exact (Hr r).
        -- intros y Hy. rewrite Ey. destruct (Atom.eq_dec y b) as [->|_]; [ exfalso; exact (Hy (or_introl eq_refl)) | ].
           exact (Hf y (fun C => Hy (or_intror C))).
        -- intros y. rewrite Ey. destruct (Atom.eq_dec y b) as [_|_]; [ right; right; reflexivity | exact (Hs y) ].
Qed.

Lemma push_sort_r_shape : forall l D k n s D' n', push_sort_r D k l n = (s, D', n') ->
  (forall x, sT s x = typ_Var x) /\ (forall q, exists q', sR s q = row_Var q').
Proof.
  induction l as [|b l IH]; intros D k n s D' n' H; cbn [push_sort_r] in H.
  - injection H as <- _ _. exact (conj (fun _ => eq_refl) (fun q => ex_intro _ q eq_refl)).
  - destruct (finer_b (rk_sort (drk D b)) k); [ exact (IH _ _ _ _ _ _ H) | ].
    destruct (finer_b k (rk_sort (drk D b))); [ | exact (IH _ _ _ _ _ _ H) ].
    destruct (push_sort_r (rupd D (ea n) (RK k (rk_lacks (drk D b)))) k l (S n)) as [[s1 D1] n1] eqn:E.
    injection H as <- _ _. destruct (IH _ _ _ _ _ _ E) as [Ht Hq]. split.
    + intros x. change (apT s1 (typ_Var x) = typ_Var x). exact (Ht x).
    + intros q. change (exists q', apR s1 (sR (sbR b (row_Var (ea n))) q) = row_Var q').
      unfold sbR. cbn [sR]. destruct (Atom.eq_dec q b); [ exact (Hq (ea n)) | exact (Hq q) ].
Qed.

Lemma In_elements : forall y S, In y (AtomSetImpl.elements S) -> y `in` S.
Proof. intros y S H. apply AtomSetImpl.elements_2. apply SetoidList.In_InA; [ exact eq_equivalence | exact H ]. Qed.

(* No presence atom sits where a sort reaches. *)
Lemma Pos_live : forall PA,
  (forall T, Pos PA T -> pf T -> forall y, y `in` ftv_live T -> ~ PA y) /\
  (forall R, PosR PA R -> prf R -> forall y, y `in` ftv_live_row R -> ~ PA y).
Proof.
  intros PA. unfold Pos, PosR. apply typ_row_mutind; cbn [tok rok pf prf ftv_live ftv_live_row];
    try (intros until y; intros Hy; exfalso; clear -Hy; fsetdec); try (intros; contradiction).
  - intros A IHA B IHB [OA OB] [FA FB] y Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; eauto.
  - intros R IH O F y Hy. exact (IH O F y Hy).
  - intros x O _ y Hy. assert (y = x) by (clear -Hy; fsetdec). subst. exact O.
  - intros w A IH O [F _] y Hy. exact (IH O F y Hy).
  - intros l T IHT R IHR [OT OR] [FT FR] y Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; eauto.
  - intros l P _ T IHT R IHR (_ & OT & OR) (_ & FT & FR) y Hy.
    destruct (is_abs P); [ eauto | apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; eauto ].
Qed.

Lemma Pos_fld : forall PA,
  (forall T, Pos PA T -> pf T -> forall y, y `in` ftv_fld T -> ~ PA y) /\
  (forall R, PosR PA R -> prf R -> forall y, y `in` ftv_fld_row R -> ~ PA y).
Proof.
  intros PA. unfold Pos, PosR. apply typ_row_mutind; cbn [tok rok pf prf ftv_fld ftv_fld_row];
    try (intros until y; intros Hy; exfalso; clear -Hy; fsetdec); try (intros; contradiction).
  - intros A IHA B IHB [OA OB] [FA FB] y Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; eauto.
  - intros R IH O F y Hy. exact (IH O F y Hy).
  - intros x O _ y Hy. assert (y = x) by (clear -Hy; fsetdec). subst. exact O.
  - intros w A IH O [F _] y Hy. exact (IH O F y Hy).
  - intros l T IHT R IHR [OT OR] [FT FR] y Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; eauto.
  - intros l P _ T IHT R IHR (_ & OT & OR) (_ & FT & FR) y Hy.
    apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; eauto.
Qed.

Lemma ftv_live_sub : (forall T x, x `in` ftv_live T -> x `in` ftv_typ T) /\
  (forall R x, x `in` ftv_live_row R -> x `in` ftv_row R).
Proof.
  apply typ_row_mutind; cbn [ftv_live ftv_live_row ftv_typ ftv_row]; try (intros until x; intros Hx; clear -Hx; fsetdec).
  - intros A IHA B IHB x Hx. apply AtomSetFacts.union_iff in Hx as [Hx|Hx]; [ apply IHA in Hx | apply IHB in Hx ]; clear -Hx; fsetdec.
  - intros R IH x Hx. exact (IH x Hx).
  - intros B IH x Hx. exact (IH x Hx).
  - intros w A IH x Hx. exact (IH x Hx).
  - intros l T IHT R IHR x Hx. apply AtomSetFacts.union_iff in Hx as [Hx|Hx]; [ apply IHT in Hx | apply IHR in Hx ]; clear -Hx; fsetdec.
  - intros l P _ T IHT R IHR x Hx. destruct (is_abs P); [ apply IHR in Hx; clear -Hx; fsetdec | ].
    apply AtomSetFacts.union_iff in Hx as [Hx|Hx]; [ apply IHT in Hx | apply IHR in Hx ]; clear -Hx; fsetdec.
Qed.

Lemma ap_sbT_notin : forall a X Y, a `notin` ftv_typ Y -> apT (sbT a X) Y = Y.
Proof.
  intros a X Y H. rewrite <- (apT_id Y) at 2. unfold apT.
  apply (proj1 ap_ext_mut); [ | intros; reflexivity ].
  intros b Hb. cbn [sT sbT sid]. destruct (Atom.eq_dec b a) as [->|_]; [ contradiction | reflexivity ].
Qed.

Lemma ap_sbR_notin : forall r X Y, r `notin` frv_row Y -> apR (sbR r X) Y = Y.
Proof.
  intros r X Y H. rewrite <- (apR_id Y) at 2. unfold apR.
  apply (proj2 ap_ext_mut); [ intros; reflexivity | ].
  intros q Hq. cbn [sR sbR sid]. destruct (Atom.eq_dec q r) as [->|_]; [ contradiction | reflexivity ].
Qed.

(* The bound atom [a]'s image is the step's image of the bound type [T]; every other atom's
   image has no entry.  Then the step is a leaf for FieldClass. *)
Lemma fc_bindT : forall (D D' : denv) C s PA a T, rkres D D' (sR s) ->
  a `notin` ftv_typ T -> sT s a = apT s T -> Pos PA T -> FcT D C T ->
  (forall y b, PA y -> sT s y = typ_Var b -> b = y) ->
  (forall x, x <> a -> forall C', FcT D' C' (sT s x)) -> (forall q C', FcR D' C' (sR s q)) ->
  FcLeaf PA C s D'.
Proof.
  intros D D' C s PA a T Hk Na Ea OT FT Hp Hx Hq.
  assert (FX : FcT D' (fun b => apT s (C b)) (apT s T)).
  { refine (proj1 (fc_img D D' C s PA (fun x => x `in` ftv_typ T) (fun q => q `in` frv_typ T) Hk
                     (fun y b _ => Hp y b) _ (fun q _ => Hq q _)) T OT (proj1 atO_self T) FT).
    intros x Hx' _. apply Hx. intros ->. exact (Na Hx'). }
  refine (conj Hp (conj (fun q => Hq q _) _)).
  intros x _. destruct (Atom.eq_dec x a) as [->|Hne]; [ rewrite Ea; exact FX | exact (Hx x Hne _) ].
Qed.

Lemma fc_bindR : forall (D D' : denv) C s PA r R, rkres D D' (sR s) ->
  r `notin` frv_row R -> sR s r = apR s R -> PosR PA R -> FcR D C R ->
  (forall y b, PA y -> sT s y = typ_Var b -> b = y) ->
  (forall x C', ~ PA x -> FcT D' C' (sT s x)) -> (forall q, q <> r -> forall C', FcR D' C' (sR s q)) ->
  FcLeaf PA C s D'.
Proof.
  intros D D' C s PA r R Hk Nr Er OR FR Hp Hx Hq.
  assert (FX : FcR D' (fun b => apT s (C b)) (apR s R)).
  { refine (proj2 (fc_img D D' C s PA (fun x => x `in` ftv_row R) (fun q => q `in` frv_row R) Hk
                     (fun y b _ => Hp y b) (fun x _ Px => Hx x _ Px) _) R OR (proj2 atO_self R) FR).
    intros q Hq'. apply Hq. intros ->. exact (Nr Hq'). }
  refine (conj Hp (conj _ (fun x Px => Hx x _ Px))).
  intros q. destruct (Atom.eq_dec q r) as [->|Hne]; [ rewrite Er; exact FX | exact (Hq q Hne _) ].
Qed.

Lemma fc_bind_prop0 : forall D a T n s D' n' C PA,
  bind_prop0 D a T n = Some (s, D', n') -> DOk D n -> EvT (typ_Var a) -> EvT T -> old n a -> ~ PA a ->
  pf T -> Pos PA T -> FcT D C T -> FcLeaf PA C s D'.
Proof.
  intros D a T n s D' n' C PA H Hd Ea ET Oa Pa HT OT FT.
  destruct (bind_prop0_sound _ _ _ _ _ _ _ H Ea ET) as (_ & _ & Hg).
  pose proof (Good_rkres _ _ _ _ _ (GoodU_Good _ _ _ _ _ Hd Hg)) as Hk.
  unfold bind_prop0 in H. destruct (occT a T) eqn:Eo; [ discriminate H | ].
  destruct (push_sort D (D a) (AtomSetImpl.elements (ftv_live T)) n) as [[sp D1] n1] eqn:Ep.
  destruct (push_sort_r D1 (D1 a) (AtomSetImpl.elements (frv_live T)) n1) as [[sr D2] n2] eqn:Er.
  cbv zeta in H. destruct (occT a (apT sr (apT sp T))) eqn:Eo'; [ discriminate H | ].
  destruct (sat_b D2 (D2 a) (apT sr (apT sp T))); [ | discriminate H ]. injection H as <- _ _.
  set (T' := apT sr (apT sp T)) in *.
  pose proof (proj1 (occT_false _ _ Eo)) as Na. pose proof (proj1 (occT_false _ _ Eo')) as Na'.
  destruct (push_sort_shape _ _ _ _ _ _ _ Ep) as (Spr & Spf & Sps).
  destruct (push_sort_r_shape _ _ _ _ _ _ _ Er) as [Srt Srq].
  assert (Img : forall y, sT (scomp (sbT a T') (scomp sr sp)) y = apT (sbT a T') (apT sr (sT sp y)))
    by reflexivity.
  assert (Iv : forall z, apT (sbT a T') (apT sr (typ_Var z)) = if Atom.eq_dec z a then T' else typ_Var z).
  { intros z. change (apT (sbT a T') (sT sr z) = if Atom.eq_dec z a then T' else typ_Var z). rewrite Srt. reflexivity. }
  apply (fc_bindT D D' C _ PA a T Hk Na).
  - rewrite Img, <- !apT_comp. fold T'. rewrite (ap_sbT_notin a T' T' Na').
    assert (Nl : ~ In a (AtomSetImpl.elements (ftv_live T)))
      by (intros Hi; exact (Na (proj1 ftv_live_sub T a (In_elements _ _ Hi)))).
    rewrite (Spf a Nl), Iv. destruct (Atom.eq_dec a a) as [_|C0]; [ reflexivity | contradiction ].
  - exact OT.
  - exact FT.
  - intros y b Py Eb. rewrite Img in Eb.
    assert (Ny : ~ In y (AtomSetImpl.elements (ftv_live T)))
      by (intros Hi; exact (proj1 (Pos_live PA) T OT HT y (In_elements _ _ Hi) Py)).
    rewrite (Spf y Ny), Iv in Eb. destruct (Atom.eq_dec y a) as [->|_]; [ contradiction | ].
    injection Eb as <-. reflexivity.
  - intros x Hx C'. rewrite Img.
    destruct (Sps x) as [E|[(m & Hm & E)|E]]; rewrite E; [ rewrite Iv | rewrite Iv | exact I ].
    + destruct (Atom.eq_dec x a); [ contradiction | exact I ].
    + destruct (Atom.eq_dec (ea m) a) as [E2|_]; [ exfalso; exact (Oa m Hm (eq_sym E2)) | exact I ].
  - intros q C'. change (FcR D' C' (apR (sbT a T') (apR sr (sR sp q)))). rewrite Spr.
    change (FcR D' C' (apR (sbT a T') (sR sr q))). destruct (Srq q) as (q' & ->). exact I.
Qed.

Lemma bool_ok : forall ps, (forall p, In p ps -> ev p) -> OkS (bool_sub ps).
Proof.
  induction ps as [|p ps IH]; intros Hev; cbn [bool_sub]; [ exact OkS_id | ].
  exact (OkS_comp _ _ (IH (fun q Hq => Hev q (or_intror Hq))) (OkS_sbT p typ_Bool (Hev p (or_introl eq_refl)) EvT_Bool I)).
Qed.

Lemma fc_bind_prop : forall D a T n s D' n' C PA,
  bind_prop D a T n = Some (s, D', n') -> DOk D n -> EvT (typ_Var a) -> EvT T -> old n a -> ~ PA a ->
  pf T -> Pos PA T -> FcT D C T -> FcLeaf PA C s D'.
Proof.
  intros D a T n s D' n' C PA H Hd Ea ET Oa Pa HT OT FT. unfold bind_prop in H.
  destruct (bind_prop0 D a T n) as [[[s0 D0] n0]|] eqn:E0.
  - injection H as <- <- <-. exact (fc_bind_prop0 _ _ _ _ _ _ _ C PA E0 Hd Ea ET Oa Pa HT OT FT).
  - destruct (occT a T) eqn:Eo; [ discriminate H | ].
    destruct (forced (D a) T) as [|p0 ps0] eqn:Ef; [ discriminate H | ].
    remember (p0 :: ps0) as ps eqn:Eps; clear Eps.
    destruct (forallb (fun p => sat_b D (D p) typ_Bool) ps) eqn:Eb; [ | discriminate H ].
    destruct (bind_prop0 D a (apT (bool_sub ps) T) n) as [[[s1 D1] n1]|] eqn:E1; [ | discriminate H ].
    injection H as <- <- <-.
    assert (Hps : forall p, In p ps -> ev p).
    { intros p Hp. apply (proj1 ET). apply (forced_ftv (D a) T). rewrite Ef. exact Hp. }
    assert (ET1 : EvT (apT (bool_sub ps) T)) by exact (EvT_ap _ _ (bool_ok ps Hps) ET).
    destruct (bind_prop0_sound _ _ _ _ _ _ _ E1 Ea ET1) as (_ & _ & Hg).
    pose proof (Good_rkres _ _ _ _ _ (GoodU_Good _ _ _ _ _ Hd Hg)) as Hk.
    apply (FcLeaf_comp PA C (bool_sub ps) D D1 s1 (FcLeaf_bool PA C ps D)); [ | exact Hk | exact (proj1 (Pos_bool PA ps)) | exact (proj2 (Pos_bool PA ps)) ].
    apply (fc_bind_prop0 _ _ _ _ _ _ _ _ PA E1 Hd Ea ET1 Oa Pa).
    + exact (proj1 (pf_bool_ap ps) T HT).
    + exact (proj1 (Pos_bool_ap PA ps) T OT).
    + exact (proj1 (fc_bool0 D D C PA ps (rkres_id D)) T OT FT).
Qed.

Lemma fc_bind_prop_nf : forall D a T n s D' n' C PA,
  bind_prop_nf D a T n = Some (s, D', n') -> DOk D n -> EvT (typ_Var a) -> EvT T -> old n a -> ~ PA a ->
  pf T -> Pos PA T -> FcT D C T -> FcLeaf PA C s D'.
Proof.
  intros D a T n s D' n' C PA H Hd Ea ET Oa Pa HT OT FT.
  destruct (bind_prop_nf_inv _ _ _ _ _ H) as (s1 & D1 & n1 & Ex & _ & _ & E1).
  injection Ex as -> <- <-.
  set (ps := occ_pres a T) in *. set (DL := lack_pres D n ps T) in *.
  pose proof (lack_pres_good D n ps T Hd) as GL. fold DL in GL.
  pose proof (Good_DOk _ _ _ _ _ GL) as HdL.
  assert (Hps : forall p, In p ps -> ev p) by (intros p Hp; apply (proj1 ET); exact (occ_pres_ftv _ _ _ Hp)).
  assert (ET1 : EvT (nfT DL (apT (bool_sub ps) T))) by exact (EvT_nfT _ _ (EvT_ap _ _ (bool_ok ps Hps) ET)).
  destruct (bind_prop_sound _ _ _ _ _ _ _ E1 Ea ET1) as (_ & _ & Hg).
  pose proof (Good_rkres _ _ _ _ _ (GoodU_Good _ _ _ _ _ HdL Hg)) as Hk.
  apply (FcLeaf_comp PA C (bool_sub ps) DL D' s1 (FcLeaf_bool PA C ps DL)); [ | exact Hk | exact (proj1 (Pos_bool PA ps)) | exact (proj2 (Pos_bool PA ps)) ].
  apply (fc_bind_prop _ _ _ _ _ _ _ _ PA E1 HdL Ea ET1 Oa Pa).
  - exact (proj1 (pf_nf DL) _ (proj1 (pf_bool_ap ps) T HT)).
  - exact (Pos_nfT PA DL _ (proj1 (Pos_bool_ap PA ps) T OT)).
  - exact (proj1 (fc_bool D DL C PA ps (proj2 (Good_KR _ _ _ _ _ GL))) T OT FT).
Qed.

Lemma fc_bind_propD : forall D a T n s D' n' C PA,
  bind_propD D a T n = Some (s, D', n') -> DOk D n -> EvT (typ_Var a) -> EvT T -> old n a -> ~ PA a ->
  pf T -> Pos PA T -> FcT D C T -> FcLeaf PA C s D'.
Proof.
  intros D a T n s D' n' C PA H Hd Ea ET Oa Pa HT OT FT. unfold bind_propD in H.
  destruct (bind_prop D a T n) as [[[s0 D0] n0]|] eqn:E0.
  - injection H as <- <- <-. exact (fc_bind_prop _ _ _ _ _ _ _ C PA E0 Hd Ea ET Oa Pa HT OT FT).
  - exact (fc_bind_prop_nf _ _ _ _ _ _ _ C PA H Hd Ea ET Oa Pa HT OT FT).
Qed.

(* A step that renames atoms to atoms (or a type atom to [Float]) and no presence atom. *)
Lemma fc_ren : forall PA C s (D : denv), (forall y b, PA y -> sT s y = typ_Var b -> b = y) ->
  (forall x, (exists z, sT s x = typ_Var z) \/ sT s x = typ_Float) -> (forall q, exists q', sR s q = row_Var q') ->
  FcLeaf PA C s D.
Proof.
  intros PA C s D Hp Hx Hq. refine (conj Hp (conj _ _)).
  - intros q. destruct (Hq q) as (q' & ->). exact I.
  - intros x _. destruct (Hx x) as [(z & ->)| ->]; exact I.
Qed.

Lemma fc_vv : forall PA C a b (D : denv), ~ PA a -> ~ PA b ->
  FcLeaf PA C (sbT a (typ_Var b)) D /\ FcLeaf PA C (meet_float a b) D.
Proof.
  intros PA C a b D Pa Pb. split; apply fc_ren; try (intros q; exists q; reflexivity).
  - intros y c Py. unfold sbT. cbn [sT]. destruct (Atom.eq_dec y a) as [->|_]; [ contradiction | ].
    intros E. injection E as <-. reflexivity.
  - intros x. unfold sbT. cbn [sT]. destruct (Atom.eq_dec x a); left; eexists; reflexivity.
  - intros y c Py. change (apT (sbT b typ_Float) (sT (sbT a typ_Float) y) = typ_Var c -> c = y).
    unfold sbT. cbn [sT]. destruct (Atom.eq_dec y a) as [->|_]; [ contradiction | ].
    change (sT (sbT b typ_Float) y = typ_Var c -> c = y). unfold sbT. cbn [sT].
    destruct (Atom.eq_dec y b) as [->|_]; [ contradiction | ]. intros E. injection E as <-. reflexivity.
  - intros x. change ((exists z, apT (sbT b typ_Float) (sT (sbT a typ_Float) x) = typ_Var z) \/
                      apT (sbT b typ_Float) (sT (sbT a typ_Float) x) = typ_Float).
    unfold sbT. cbn [sT]. destruct (Atom.eq_dec x a); [ right; reflexivity | ].
    change ((exists z, sT (sbT b typ_Float) x = typ_Var z) \/ sT (sbT b typ_Float) x = typ_Float).
    unfold sbT. cbn [sT]. destruct (Atom.eq_dec x b); [ right; reflexivity | left; eexists; reflexivity ].
Qed.

Lemma Pos_rowren : forall PA sq, (forall x, sT sq x = typ_Var x) -> (forall q, exists q', sR sq q = row_Var q') ->
  (forall T, Pos PA T -> Pos PA (apT sq T)) /\ (forall R, PosR PA R -> PosR PA (apR sq R)).
Proof.
  intros PA sq Ht Hq. unfold Pos, PosR. apply tok_ap.
  - intros x Hx. rewrite Ht. exact Hx.
  - intros q _. destruct (Hq q) as (q' & ->). exact I.
  - intros p Hp. rewrite Ht. exact Hp.
Qed.

Lemma prf_rowren : forall sq R, (forall x, sT sq x = typ_Var x) -> (forall q, exists q', sR sq q = row_Var q') ->
  prf R -> prf (apR sq R).
Proof.
  intros sq R Ht Hq H. apply (proj2 (pf_ap sq)); [ exact H | intros x _; rewrite Ht; exact I | ].
  intros q _. destruct (Hq q) as (q' & ->). exact I.
Qed.

Lemma fc_bind_row_fin : forall r R sq D0 n0 s D' n' (D : denv) C PA n,
  bind_row_fin r R sq D0 n0 = Some (s, D', n') -> rkres D D' (sR s) -> old n r ->
  (forall x, sT sq x = typ_Var x) -> (forall q, sR sq q = row_Var q \/ sR sq q = row_Var (ea n)) ->
  sR sq r = row_Var r -> r `notin` frv_row R -> prf R -> PosR PA R -> FcR D C R -> FcLeaf PA C s D'.
Proof.
  intros r R sq D0 n0 s D' n' D C PA n H Hk Or Hqt Hqq Hqr Nr HR OR FR. unfold bind_row_fin in H.
  assert (Hqe : forall q, exists q', sR sq q = row_Var q')
    by (intros q; destruct (Hqq q) as [E|E]; eexists; exact E).
  set (R0 := apR sq R) in *.
  destruct (push_sort D0 (rk_sort (drk D0 r)) (AtomSetImpl.elements (ftv_fld_row R0)) n0) as [[sp D1] n1] eqn:Ep.
  cbv zeta in H. destruct (occR r (apR sp R0)) eqn:Eo; [ discriminate H | ].
  destruct (rsat_b D1 (rk_sort (drk D1 r)) (apR sp R0) && lacks_ok (drk D1 r) (apR sp R0)); [ | discriminate H ].
  injection H as <- _ _. set (R1 := apR sp R0) in *.
  pose proof (proj1 (occR_false _ _ Eo)) as Nr1.
  destruct (push_sort_shape _ _ _ _ _ _ _ Ep) as (Spr & Spf & Sps).
  assert (Img : forall y, sT (scomp (sbR r R1) (scomp sp sq)) y = apT (sbR r R1) (sT sp y)).
  { intros y. change (apT (sbR r R1) (apT sp (sT sq y)) = apT (sbR r R1) (sT sp y)). rewrite Hqt. reflexivity. }
  assert (Vr : forall z, apR (sbR r R1) (row_Var z) = if Atom.eq_dec z r then R1 else row_Var z) by reflexivity.
  apply (fc_bindR D D' C _ PA r R Hk Nr).
  - change (apR (sbR r R1) (apR sp (sR sq r)) = apR (scomp (sbR r R1) (scomp sp sq)) R).
    rewrite <- !apR_comp. fold R0 R1. rewrite (ap_sbR_notin r R1 R1 Nr1), Hqr.
    change (apR (sbR r R1) (sR sp r) = R1). rewrite Spr, Vr. destruct (Atom.eq_dec r r); [ reflexivity | contradiction ].
  - exact OR.
  - exact FR.
  - intros y b Py Eb. rewrite Img in Eb.
    assert (Ny : ~ In y (AtomSetImpl.elements (ftv_fld_row R0))).
    { intros Hi. refine (proj2 (Pos_fld PA) R0 _ _ y (In_elements _ _ Hi) Py).
      - exact (proj2 (Pos_rowren PA sq Hqt Hqe) R OR).
      - exact (prf_rowren sq R Hqt Hqe HR). }
    rewrite (Spf y Ny) in Eb. injection Eb as <-. reflexivity.
  - intros x C' _. rewrite Img. destruct (Sps x) as [E|[(m & _ & E)|E]]; rewrite E; exact I.
  - intros q Hne C'. change (FcR D' C' (apR (sbR r R1) (apR sp (sR sq q)))).
    destruct (Hqq q) as [E|E]; rewrite E.
    + change (FcR D' C' (apR (sbR r R1) (sR sp q))). rewrite Spr, Vr. destruct (Atom.eq_dec q r); [ contradiction | exact I ].
    + change (FcR D' C' (apR (sbR r R1) (sR sp (ea n)))). rewrite Spr, Vr.
      destruct (Atom.eq_dec (ea n) r) as [E2|_]; [ exfalso; exact (Or n (le_n n) (eq_sym E2)) | exact I ].
Qed.

Lemma fc_bind_row_core : forall D r R n s D' n' C PA,
  bind_row_core D r R n = Some (s, D', n') -> DOk D n -> EvR (row_Var r) -> EvR R -> old n r ->
  prf R -> PosR PA R -> FcR D C R -> FcLeaf PA C s D'.
Proof.
  intros D r R n s D' n' C PA H Hd Er ER Or HR OR FR.
  destruct (bind_row_core_sound _ _ _ _ _ _ _ H Er ER) as (_ & _ & Hg).
  pose proof (Good_rkres _ _ _ _ _ (GoodU_Good _ _ _ _ _ Hd Hg)) as Hk.
  unfold bind_row_core in H. destruct (occR r R) eqn:Eo; [ discriminate H | ].
  pose proof (proj1 (occR_false _ _ Eo)) as Nr.
  destruct (row_tail R) as [q|] eqn:Et.
  - assert (Hqr : q <> r) by (intros ->; exact (Nr (row_tail_frv _ _ Et))).
    apply (fc_bind_row_fin r R _ _ _ s D' n' D C PA n H Hk Or); try assumption.
    + intros x. reflexivity.
    + intros q0. unfold sbR. cbn [sR]. destruct (Atom.eq_dec q0 q); [ right | left ]; reflexivity.
    + unfold sbR. cbn [sR]. destruct (Atom.eq_dec r q) as [->|_]; [ contradiction | reflexivity ].
  - apply (fc_bind_row_fin r R sid _ _ s D' n' D C PA n H Hk Or); try assumption;
      try (intros; left); reflexivity.
Qed.

Lemma fc_bind_row0 : forall D r R n s D' n' C PA,
  bind_row0 D r R n = Some (s, D', n') -> DOk D n -> EvR (row_Var r) -> EvR R -> old n r ->
  prf R -> PosR PA R -> FcR D C R -> FcLeaf PA C s D'.
Proof.
  intros D r R n s D' n' C PA H Hd Er ER Or HR OR FR. unfold bind_row0 in H. cbv zeta in H.
  set (ps := abs_vars (drk D r) R) in *.
  destruct (forallb (fun p => sat_b D (D p) typ_Bool) ps) eqn:Ef; [ | discriminate H ].
  set (R0 := apR (bool_sub ps) R) in *.
  destruct (occR r R0) eqn:Eo; [ discriminate H | ].
  destruct (push_sort_r D (rk_sort (drk D r)) (AtomSetImpl.elements (frv_fld_row R0)) n) as [[sr D1] n1] eqn:Ep.
  destruct (bind_row_core D1 r (apR sr R0) n1) as [[[s1 D2] n2]|] eqn:E; [ | discriminate H ].
  injection H as <- <- <-.
  assert (Hps : forall p, In p ps -> ev p) by (intros p Hp; exact ((proj1 ER) p (abs_vars_ftv _ _ _ Hp))).
  assert (ER0 : EvR R0) by exact (EvR_ap _ _ (bool_ok ps Hps) ER).
  assert (Hevr : forall b, In b (AtomSetImpl.elements (frv_fld_row R0)) -> ev b)
    by (intros b Hb; apply (proj2 ER0); apply frv_fld_row_sub; exact (In_elements _ _ Hb)).
  destruct (push_sort_r_good _ _ _ _ _ _ _ Ep Hevr) as (Hsr & [Hle Hgr] & _).
  pose proof (Hgr Hd) as Gr. pose proof (Good_rkres _ _ _ _ _ Gr) as Hkr. pose proof (Good_DOk _ _ _ _ _ Gr) as Hd1.
  destruct (push_sort_r_shape _ _ _ _ _ _ _ Ep) as [Srt Srq].
  assert (ER1 : EvR (apR sr R0)) by exact (EvR_ap _ _ Hsr ER0).
  destruct (bind_row_core_sound _ _ _ _ _ _ _ E Er ER1) as (_ & _ & Hg1).
  pose proof (Good_rkres _ _ _ _ _ (GoodU_Good _ _ _ _ _ Hd1 Hg1)) as Hk1.
  set (u := scomp sr (bool_sub ps)).
  assert (Lu : FcLeaf PA C u D1).
  { refine (FcLeaf_comp PA C (bool_sub ps) D D1 sr (FcLeaf_bool PA C ps D) _ Hkr
             (proj1 (Pos_bool PA ps)) (proj2 (Pos_bool PA ps))).
    apply fc_ren; [ intros y b _; rewrite Srt; intros Eb; injection Eb as <-; reflexivity
                  | intros x; left; exists x; exact (Srt x) | exact Srq ]. }
  assert (Hku : rkres D D1 (sR u)).
  { intros q. change (rkok D1 (drk D q) (apR sr (sR (bool_sub ps) q))). rewrite bool_sub_R. exact (Hkr q). }
  assert (Pu : (forall x, ~ PA x -> Pos PA (sT u x)) /\ (forall q, PosR PA (sR u q))).
  { split.
    - intros x Px. change (Pos PA (apT sr (sT (bool_sub ps) x))).
      destruct (bool_sub_T_cases ps x) as [E1|E1]; rewrite E1; [ | exact I ].
      change (Pos PA (sT sr x)). rewrite Srt. exact Px.
    - intros q. change (PosR PA (apR sr (sR (bool_sub ps) q))). rewrite bool_sub_R.
      change (PosR PA (sR sr q)). destruct (Srq q) as (q' & ->). exact I. }
  apply (FcLeaf_comp PA C u D1 D2 s1 Lu); [ | exact Hk1 | exact (proj1 Pu) | exact (proj2 Pu) ].
  destruct Lu as (Up & Uq & Ux).
  apply (fc_bind_row_core _ _ _ _ _ _ _ _ PA E Hd1 Er ER1).
  - intros m Hm. apply Or. lia.
  - exact (prf_rowren sr R0 Srt Srq (proj2 (pf_bool_ap ps) R HR)).
  - exact (proj2 (Pos_rowren PA sr Srt Srq) R0 (proj2 (Pos_bool_ap PA ps) R OR)).
  - assert (Eu : apR sr R0 = apR u R) by (unfold R0, u; apply apR_comp). rewrite Eu.
    exact (proj2 (fc_img D D1 C u PA (fun _ => True) (fun _ => True) Hku (fun y b _ => Up y b)
                    (fun x _ => Ux x) (fun q _ => Uq q)) R OR (proj2 atO_all R) FR).
Qed.

Lemma fc_bind_row : forall D r R n s D' n' C PA,
  bind_row D r R n = Some (s, D', n') -> DOk D n -> EvR (row_Var r) -> EvR R -> old n r ->
  prf R -> PosR PA R -> FcR D C R -> FcLeaf PA C s D'.
Proof.
  intros D r R n s D' n' C PA H Hd Er ER Or HR OR FR. unfold bind_row in H.
  destruct (bind_row0 D r R n) as [[[s0 D0] n0]|] eqn:E0.
  - injection H as <- <- <-. exact (fc_bind_row0 _ _ _ _ _ _ _ C PA E0 Hd Er ER Or HR OR FR).
  - destruct (forced_row (rk_sort (drk D r)) R) as [|p0 ps0] eqn:Ef; [ discriminate H | ].
    remember (p0 :: ps0) as ps eqn:Eps; clear Eps.
    destruct (forallb (fun p => sat_b D (D p) typ_Bool) ps) eqn:Eb; [ | discriminate H ].
    destruct (bind_row0 D r (apR (bool_sub ps) R) n) as [[[s1 D1] n1]|] eqn:E1; [ | discriminate H ].
    injection H as <- <- <-.
    assert (Hps : forall p, In p ps -> ev p).
    { intros p Hp. apply (proj1 ER). apply (forced_row_ftv (rk_sort (drk D r)) R). rewrite Ef. exact Hp. }
    assert (ER1 : EvR (apR (bool_sub ps) R)) by exact (EvR_ap _ _ (bool_ok ps Hps) ER).
    destruct (bind_row0_sound _ _ _ _ _ _ _ E1 Er ER1) as (_ & _ & Hg).
    pose proof (Good_rkres _ _ _ _ _ (GoodU_Good _ _ _ _ _ Hd Hg)) as Hk.
    apply (FcLeaf_comp PA C (bool_sub ps) D D1 s1 (FcLeaf_bool PA C ps D));
      [ | exact Hk | exact (proj1 (Pos_bool PA ps)) | exact (proj2 (Pos_bool PA ps)) ].
    apply (fc_bind_row0 _ _ _ _ _ _ _ _ PA E1 Hd Er ER1 Or).
    + exact (proj2 (pf_bool_ap ps) R HR).
    + exact (proj2 (Pos_bool_ap PA ps) R OR).
    + exact (proj2 (fc_bool0 D D C PA ps (rkres_id D)) R OR FR).
Qed.

Lemma fc_bind_row_nf : forall D r R n s D' n' C PA,
  bind_row_nf D r R n = Some (s, D', n') -> DOk D n -> EvR (row_Var r) -> EvR R -> old n r ->
  prf R -> PosR PA R -> FcR D C R -> FcLeaf PA C s D'.
Proof.
  intros D r R n s D' n' C PA H Hd Er ER Or HR OR FR. unfold bind_row_nf in H.
  set (ps := cut_vars D r R) in *.
  destruct (forallb (fun p => sat_b D (D p) typ_Bool) ps) eqn:Ef; [ | discriminate H ].
  cbv zeta in H. set (DL := lack_pres_row D n ps R) in *.
  pose proof (lack_pres_row_good D n ps R Hd) as GL. fold DL in GL.
  pose proof (Good_DOk _ _ _ _ _ GL) as HdL.
  assert (Hps : forall p, In p ps -> ev p) by (intros p Hp; apply (proj1 ER); exact (cut_vars_ftv _ _ _ _ Hp)).
  assert (ER0 : EvR (nfR DL (apR (bool_sub ps) R))) by exact (EvR_nfR _ _ (EvR_ap _ _ (bool_ok ps Hps) ER)).
  assert (HR0 : prf (nfR DL (apR (bool_sub ps) R))) by exact (proj2 (pf_nf DL) _ (proj2 (pf_bool_ap ps) R HR)).
  assert (OR0 : PosR PA (nfR DL (apR (bool_sub ps) R))) by exact (Pos_nf PA DL _ (proj2 (Pos_bool_ap PA ps) R OR)).
  assert (FR0 : FcR DL (fun b => apT (bool_sub ps) (C b)) (nfR DL (apR (bool_sub ps) R)))
    by exact (proj2 (fc_bool D DL C PA ps (proj2 (Good_KR _ _ _ _ _ GL))) R OR FR).
  assert (After : forall R0 s1 D1 n1, R0 = nfR DL (apR (bool_sub ps) R) -> bind_row DL r R0 n = Some (s1, D1, n1) ->
            FcLeaf PA C (scomp s1 (bool_sub ps)) D1).
  { intros R0 s1 D1 n1 -> E1.
    destruct (bind_row_sound _ _ _ _ _ _ _ E1 Er ER0) as (_ & _ & Hg).
    pose proof (Good_rkres _ _ _ _ _ (GoodU_Good _ _ _ _ _ HdL Hg)) as Hk.
    apply (FcLeaf_comp PA C (bool_sub ps) DL D1 s1 (FcLeaf_bool PA C ps DL));
      [ | exact Hk | exact (proj1 (Pos_bool PA ps)) | exact (proj2 (Pos_bool PA ps)) ].
    exact (fc_bind_row _ _ _ _ _ _ _ _ PA E1 HdL Er ER0 Or HR0 OR0 FR0). }
  remember (nfR DL (apR (bool_sub ps) R)) as R0 eqn:EN in H.
  destruct R0 as [| q | l T R' | l P T R'].
  - destruct (bind_row DL r row_Empty n) as [[[s1 D1] n1]|] eqn:E1; [ | discriminate H ].
    injection H as <- <- <-. exact (After _ _ _ _ EN E1).
  - destruct (Atom.eq_dec q r) as [->|Hne].
    + injection H as <- <- <-. exact (FcLeaf_bool PA C ps DL).
    + destruct (bind_row DL r (row_Var q) n) as [[[s1 D1] n1]|] eqn:E1; [ | discriminate H ].
      injection H as <- <- <-. exact (After _ _ _ _ EN E1).
  - destruct (bind_row DL r (row_Ext l T R') n) as [[[s1 D1] n1]|] eqn:E1; [ | discriminate H ].
    injection H as <- <- <-. exact (After _ _ _ _ EN E1).
  - destruct (bind_row DL r (row_Maybe l P T R') n) as [[[s1 D1] n1]|] eqn:E1; [ | discriminate H ].
    injection H as <- <- <-. exact (After _ _ _ _ EN E1).
Qed.

Lemma fc_bind_rowD : forall D r R n s D' n' C PA,
  bind_rowD D r R n = Some (s, D', n') -> DOk D n -> EvR (row_Var r) -> EvR R -> old n r ->
  prf R -> PosR PA R -> FcR D C R -> FcLeaf PA C s D'.
Proof.
  intros D r R n s D' n' C PA H Hd Er ER Or HR OR FR. unfold bind_rowD in H.
  destruct (bind_row D r R n) as [[[s0 D0] n0]|] eqn:E0.
  - injection H as <- <- <-. exact (fc_bind_row _ _ _ _ _ _ _ C PA E0 Hd Er ER Or HR OR FR).
  - exact (fc_bind_row_nf _ _ _ _ _ _ _ C PA H Hd Er ER Or HR OR FR).
Qed.

Lemma rewrite_row_shape : forall l av D R n P' T' R' s D0 n1,
  rewrite_row l av D R n = Some (P', T', R', s, D0, n1) ->
  s = sid \/ exists r P a r', s = sbR r (row_Maybe l P (typ_Var a) (row_Var r')) /\ (P = typ_Bool \/ P = typ_Var (ea n)).
Proof.
  intros l av D R. induction R as [ | r | l' T R IH | l' P T R IH ]; intros n P' T' R' s D0 n1 E; cbn [rewrite_row] in E.
  - injection E as _ _ _ <- _ _. left. reflexivity.
  - destruct (AtomSetImpl.mem r av && negb (rk_lacks (drk D r) l)); [ discriminate E | ].
    destruct (rk_lacks (drk D r) l); injection E as _ _ _ <- _ _; right; do 4 eexists;
      (split; [ reflexivity | ]); [ left | right ]; reflexivity.
  - destruct (Nat.eqb l l'); [ injection E as _ _ _ <- _ _; left; reflexivity | ].
    destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s0] D1] n2]|] eqn:E1; [ | discriminate E ].
    injection E as _ _ _ <- _ _. exact (IH _ _ _ _ _ _ _ E1).
  - destruct (Nat.eqb l l'); [ injection E as _ _ _ <- _ _; left; reflexivity | ].
    destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s0] D1] n2]|] eqn:E1; [ | discriminate E ].
    injection E as _ _ _ <- _ _. exact (IH _ _ _ _ _ _ _ E1).
Qed.

(* The rewrite onto a fresh tail adds an entry [l^p: a] with both atoms fresh: [p]'s class is
   [a].  Every other atom keeps its class. *)
Lemma fc_rewrite_row : forall l av D R n P' T' R' s D0 n1 C PA (D1 : denv),
  rewrite_row l av D R n = Some (P', T', R', s, D0, n1) -> exists C', FcStepW PA n C s D1 C'.
Proof.
  intros l av D R n P' T' R' s D0 n1 C PA D1 E.
  destruct (rewrite_row_shape _ _ _ _ _ _ _ _ _ _ _ E) as [->|(r & P & a & r' & -> & HP)];
    [ exists C; exact (FcStepW_id PA n C D1) | ].
  set (s0 := sbR r (row_Maybe l P (typ_Var a) (row_Var r'))).
  set (C' := fun b => if Atom.eq_dec b (ea n) then typ_Var a else apT s0 (C b)).
  exists C'. refine (conj _ (conj _ _)).
  - intros y b Oy _ Eb. change (typ_Var y = typ_Var b) in Eb. injection Eb as <-.
    unfold C'. destruct (Atom.eq_dec y (ea n)) as [E2|_]; [ exfalso; exact (Oy n (le_n n) E2) | apply teqD_refl ].
  - intros q _. change (FcR D1 C' (if Atom.eq_dec q r then row_Maybe l P (typ_Var a) (row_Var r') else row_Var q)).
    destruct (Atom.eq_dec q r); [ | exact I ]. refine (conj _ (conj I I)).
    intros p Ep. destruct HP as [->| ->]; [ discriminate Ep | injection Ep as <- ].
    unfold C'. destruct (Atom.eq_dec (ea n) (ea n)) as [_|C0]; [ apply teqD_refl | contradiction ].
  - intros x _ _. exact I.
Qed.
