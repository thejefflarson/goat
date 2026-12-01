(* Soundness of the generated [store_unify] on the base-and-function fragment.

   [Rep s i T] says arena node [i] stands for the calculus type [T] (Goat_ott [typ], base
   types and arrows, with an unbound variable [v] named [nm v]). [Inv] is the store
   invariant. [unify_sound]: an error-free [store_unify] from a store satisfying [Inv], on
   two nodes with representations [A] and [B], returns a store satisfying [Inv] whose
   representations of the same nodes are [sbs g A] and [sbs g B] for one substitution [g],
   and those are [teq]. It holds for every nat fuel [n]: running out of fuel is an error.
   Nodes are never rewritten in this fragment, so every other node's type only gets
   instantiated by the same [g] ([Ext]). *)
From Stdlib Require Import ZArith Lia List.
Import ListNotations.
From Metalib Require Import Metatheory.
Require Import Goat_ott.
Require Import Primitives.
Import Primitives.Primitives.
Require Import Unify.
Import Unify.Unify.
Local Open Scope Primitives_scope.

(** * The arithmetic and vector primitives, in forward form *)

Lemma bind_ok_inv : forall {A B} (c : result A) (f : A -> result B) r,
  bind c f = Ok r -> exists x, c = Ok x /\ f x = Ok r.
Proof. intros A B c f r H. destruct c as [x|e]; [exists x; auto | discriminate]. Qed.

Tactic Notation "ib" hyp(H) "->" ident(x) ident(Hx) :=
  let H0 := fresh "H0" in
  rename H into H0;
  destruct (bind_ok_inv _ _ _ H0) as [x [Hx H]]; clear H0; cbv beta in H.

Lemma mk_scalar_ok : forall ty z y, mk_scalar ty z = Ok y -> to_Z y = z.
Proof.
  intros ty z y H. unfold mk_scalar in H.
  destruct (Sumbool.sumbool_of_bool (scalar_in_bounds ty z)); [|discriminate].
  injection H as <-. reflexivity.
Qed.

Definition nid {ty} (x : scalar ty) : nat := Z.to_nat (to_Z x).

Lemma cast_u32_usize : forall x : u32, exists y, scalar_cast U32 Usize x = Ok y /\ to_Z y = to_Z x.
Proof.
  intros x. unfold scalar_cast, mk_scalar.
  destruct (Sumbool.sumbool_of_bool (scalar_in_bounds Usize (to_Z x))) as [H|H].
  - eexists; split; reflexivity.
  - exfalso. destruct x as [z [Hl Hu]]. simpl in H.
    unfold scalar_in_bounds, scalar_ge_min, scalar_le_max in H. simpl in *.
    unfold scalar_min_cons, scalar_max_cons in H. simpl in H.
    unfold u32_min, scalar_min in *. simpl in *.
    rewrite (proj2 (Z.leb_le _ _) Hl) in H. simpl in H.
    rewrite (proj2 (Z.leb_le _ _) Hu) in H. discriminate.
Qed.

Lemma cast_nat : forall (x : u32) (i : usize),
  scalar_cast U32 Usize x = Ok i -> usize_to_nat i = nid x.
Proof.
  intros x i H. unfold scalar_cast in H. apply mk_scalar_ok in H.
  unfold usize_to_nat, nid. rewrite H. reflexivity.
Qed.

Lemma cast_back : forall (i : usize) (x : u32),
  scalar_cast Usize U32 i = Ok x -> to_Z x = to_Z i.
Proof. intros i x H. unfold scalar_cast in H. exact (mk_scalar_ok _ _ _ H). Qed.

Lemma index_ok : forall {T} (v : alloc_vec_Vec T) (i : usize) x,
  alloc_vec_Vec_index (core_slice_index_SliceIndexUsizeSliceInst T) v i = Ok x ->
  nth_error (proj1_sig v) (usize_to_nat i) = Some x.
Proof.
  intros T v i x H. unfold alloc_vec_Vec_index in H. simpl in H.
  unfold core_slice_index_usize_index, list_index_usize in H.
  destruct (nth_error (proj1_sig v) (usize_to_nat i)); [|discriminate].
  injection H as ->. reflexivity.
Qed.

Lemma index_mut_ok : forall {T} (v : alloc_vec_Vec T) (i : usize) x f,
  alloc_vec_Vec_index_mut (core_slice_index_SliceIndexUsizeSliceInst T) v i = Ok (x, f) ->
  nth_error (proj1_sig v) (usize_to_nat i) = Some x /\
  forall y, proj1_sig (f y) = list_update (proj1_sig v) (usize_to_nat i) y.
Proof.
  intros T v i x f H. unfold alloc_vec_Vec_index_mut in H. simpl in H.
  unfold core_slice_index_usize_index_mut, list_index_usize in H.
  destruct (nth_error (proj1_sig v) (usize_to_nat i)) eqn:E; [|discriminate].
  injection H as -> <-. split; [reflexivity|]. intros y. reflexivity.
Qed.

Lemma push_ok : forall {T} (v : alloc_vec_Vec T) x v',
  alloc_vec_Vec_push v x = Ok v' -> proj1_sig v' = proj1_sig v ++ [x].
Proof.
  intros T v x v' H. unfold alloc_vec_Vec_push, alloc_vec_Vec_bind in H. simpl in H.
  destruct (Sumbool.sumbool_of_bool _); [|discriminate].
  injection H as <-. reflexivity.
Qed.

Lemma len_Z : forall {T} (v : alloc_vec_Vec T), to_Z (alloc_vec_Vec_len v) = Z.of_nat (length (proj1_sig v)).
Proof. intros. reflexivity. Qed.

Lemma eqb_true : forall {ty} (x y : scalar ty), (x s= y) = true <-> to_Z x = to_Z y.
Proof. intros. unfold scalar_eqb. apply Z.eqb_eq. Qed.
Lemma eqb_false : forall {ty} (x y : scalar ty), (x s= y) = false <-> to_Z x <> to_Z y.
Proof. intros. unfold scalar_eqb. apply Z.eqb_neq. Qed.
Lemma ltb_true : forall {ty} (x y : scalar ty), (x s< y) = true <-> (to_Z x < to_Z y)%Z.
Proof. intros. unfold scalar_ltb. apply Z.ltb_lt. Qed.
Lemma ltb_false : forall {ty} (x y : scalar ty), (x s< y) = false <-> (to_Z y <= to_Z x)%Z.
Proof. intros. unfold scalar_ltb. rewrite Z.ltb_ge. reflexivity. Qed.
Lemma leb_true : forall {ty} (x y : scalar ty), (x s<= y) = true <-> (to_Z x <= to_Z y)%Z.
Proof. intros. unfold scalar_leb. apply Z.leb_le. Qed.
Lemma leb_false : forall {ty} (x y : scalar ty), (x s<= y) = false <-> (to_Z y < to_Z x)%Z.
Proof. intros. unfold scalar_leb. rewrite Z.leb_gt. reflexivity. Qed.

Lemma u32_sub1 : forall (fuel i : u32),
  (fuel s= 0%u32) = false -> u32_sub fuel 1%u32 = Ok i -> to_Z i = (to_Z fuel - 1)%Z.
Proof. intros fuel i _ H. exact (mk_scalar_ok _ _ _ H). Qed.

(** * Store views *)

Definition nodes (s : Store_t) : list Node_t := proj1_sig s.(store_nodes).
Definition bnd (s : Store_t) : list (option NodeId_t) := proj1_sig s.(store_binding).
Definition bat (s : Store_t) : list u32 := proj1_sig s.(store_bound_at).
Definition srt (s : Store_t) : list Sort_t := proj1_sig s.(store_sorts).
Definition trl (s : Store_t) : list TrailEntry_t := proj1_sig s.(store_trail).
Definition shr (s : Store_t) : list (option NodeId_t) := proj1_sig s.(store_shortcut).

Lemma node_get : forall s id nd,
  store_node s id = Ok nd -> nth_error (nodes s) (nid id) = Some nd.
Proof.
  intros s id nd H. unfold store_node in H. ib H -> i Hi.
  rewrite <- (cast_nat _ _ Hi). exact (index_ok _ _ _ H).
Qed.

Lemma ix_nodes : forall s id i nd,
  scalar_cast U32 Usize id = Ok i ->
  alloc_vec_Vec_index (core_slice_index_SliceIndexUsizeSliceInst Node_t) s.(store_nodes) i = Ok nd ->
  nth_error (nodes s) (nid id) = Some nd.
Proof. intros s id i nd Hc Hi. rewrite <- (cast_nat _ _ Hc). exact (index_ok _ _ _ Hi). Qed.

Lemma ix32 : forall {T} (v : alloc_vec_Vec T) id i x,
  scalar_cast U32 Usize id = Ok i ->
  alloc_vec_Vec_index (core_slice_index_SliceIndexUsizeSliceInst T) v i = Ok x ->
  nth_error (proj1_sig v) (nid id) = Some x.
Proof. intros T v id i x Hc Hi. rewrite <- (cast_nat _ _ Hc). exact (index_ok _ _ _ Hi). Qed.

(** * Representation: the calculus type a node stands for *)

Definition base_typ (b : Base_t) : typ :=
  match b with
  | Base_Int => typ_Int
  | Base_Float => typ_Float
  | Base_Bool => typ_Bool
  | Base_Str => typ_String
  end.

Definition Nb (s : Store_t) (i : nat) : Prop :=
  exists nd, nth_error (nodes s) i = Some nd /\
    match nd with
    | Node_Var v => nth_error (bnd s) (nid v) = Some None
    | _ => True
    end.

Section Soundness.

Variable nm : nat -> atom.
Hypothesis nm_inj : forall i j, nm i = nm j -> i = j.

Inductive Rep (s : Store_t) : nat -> typ -> Prop :=
  | RBase : forall i b, nth_error (nodes s) i = Some (Node_Base b) -> Rep s i (base_typ b)
  | RFun : forall i a r A R,
      nth_error (nodes s) i = Some (Node_Fun a r) ->
      Rep s (nid a) A -> Rep s (nid r) R -> Rep s i (typ_Arrow A R)
  | RVar : forall i v,
      nth_error (nodes s) i = Some (Node_Var v) ->
      nth_error (bnd s) (nid v) = Some None ->
      Rep s i (typ_Var (nm (nid v)))
  | RBound : forall i v x T,
      nth_error (nodes s) i = Some (Node_Var v) ->
      nth_error (bnd s) (nid v) = Some (Some x) ->
      Rep s (nid x) T -> Rep s i T.

Inductive Chain (s : Store_t) : nat -> nat -> list nat -> Prop :=
  | CNil : forall i, Chain s i i []
  | CStep : forall i v x j vs,
      nth_error (nodes s) i = Some (Node_Var v) ->
      nth_error (bnd s) (nid v) = Some (Some x) ->
      Chain s (nid x) j vs -> Chain s i j (nid v :: vs).

(** * [resolve] *)

Record Inv (s : Store_t) : Prop := {
  inv_var_inj : forall i j v w,
    nth_error (nodes s) i = Some (Node_Var v) ->
    nth_error (nodes s) j = Some (Node_Var w) -> nid v = nid w -> i = j;
  inv_bound_at : forall v x, nth_error (bnd s) v = Some (Some x) ->
    exists t, nth_error (bat s) v = Some t /\ (to_Z t < Z.of_nat (length (trl s)))%Z;
  inv_short : forall v r, nth_error (shr s) v = Some (Some r) ->
    exists x vs, nth_error (bnd s) v = Some (Some x) /\ Chain s (nid x) (nid r) vs
}.

Lemma chain_app : forall s i j vs, Chain s i j vs ->
  forall k ws, Chain s j k ws -> Chain s i k (vs ++ ws).
Proof.
  intros s i j vs H. induction H as [i | i v x j vs Hn Hb Hc IH]; intros k ws H2.
  - exact H2.
  - simpl. eapply CStep; eauto.
Qed.

Lemma chain_one : forall s i v x,
  nth_error (nodes s) i = Some (Node_Var v) ->
  nth_error (bnd s) (nid v) = Some (Some x) -> Chain s i (nid x) [nid v].
Proof. intros. eapply CStep; eauto. constructor. Qed.

Lemma rep_bound_inv : forall s i T v x,
  Rep s i T -> nth_error (nodes s) i = Some (Node_Var v) ->
  nth_error (bnd s) (nid v) = Some (Some x) -> Rep s (nid x) T.
Proof.
  intros s i T v x H Hn Hb. inversion H; subst; rewrite Hn in *.
  - discriminate.
  - discriminate.
  - injection H0 as <-. rewrite Hb in H1. discriminate.
  - injection H0 as <-. rewrite Hb in H1. injection H1 as <-. assumption.
Qed.

Lemma rep_chain : forall s i T, Rep s i T ->
  exists j vs, Chain s i j vs /\ Nb s j /\ Rep s j T.
Proof.
  intros s i T H. induction H as [i b Hn | i a r A R Hn Ha IHa Hr IHr | i v Hn Hb | i v x T Hn Hb Hr IH].
  - exists i, []. repeat split; [constructor | exists (Node_Base b); auto | constructor; auto].
  - exists i, []. repeat split; [constructor | exists (Node_Fun a r); auto | econstructor; eauto].
  - exists i, []. repeat split; [constructor | exists (Node_Var v); auto | econstructor; eauto].
  - destruct IH as (j & vs & Hc & Hnb & Hj). exists j, (nid v :: vs). repeat split; auto.
    eapply CStep; eauto.
Qed.

Lemma chain_stuck : forall s i r ws, Chain s i r ws -> forall j vs, Chain s i j vs -> Nb s j ->
  exists us, Chain s r j us /\ (length us + length ws = length vs)%nat.
Proof.
  intros s i r ws H. induction H as [i | i v x r ws Hn Hb Hc IH]; intros j vs Hc2 Hnb.
  - exists vs. split; [exact Hc2 | simpl; lia].
  - inversion Hc2 as [|i0 v0 x0 j0 vs0 Hn0 Hb0 Hc0 E]; subst.
    + destruct Hnb as [nd [Hnd Hvb]]. rewrite Hn in Hnd. injection Hnd as <-.
      simpl in Hvb. rewrite Hb in Hvb. discriminate.
    + rewrite Hn in Hn0. injection Hn0 as <-. rewrite Hb in Hb0. injection Hb0 as <-.
      destruct (IH _ _ Hc0 Hnb) as (us & Hus & Hl). exists us. split; [exact Hus|]. simpl. lia.
Qed.

Lemma body_done : forall n s cur cf,
  Nb s (nid cur) -> store_resolve_loop_body n s cur = Ok cf -> cf = Done cur.
Proof.
  intros n s cur cf [nd [Hnd Hb]] H. unfold store_resolve_loop_body in H.
  ib H -> i1 Hi1. ib H -> n1 Hn1.
  pose proof (ix_nodes _ _ _ _ Hi1 Hn1) as E. rewrite Hnd in E. injection E as <-.
  destruct nd as [b|a r|v|r| |l a b c| | ]; try (injection H as <-; reflexivity).
  ib H -> i2 Hi2. ib H -> o Ho.
  pose proof (ix32 _ _ _ _ Hi2 Ho) as E. unfold bnd in Hb. rewrite Hb in E. injection E as <-.
  injection H as <-. reflexivity.
Qed.

Lemma body_cont : forall n s cur cf v x,
  nth_error (nodes s) (nid cur) = Some (Node_Var v) ->
  nth_error (bnd s) (nid v) = Some (Some x) ->
  store_resolve_loop_body n s cur = Ok cf ->
  (nth_error (shr s) (nid v) = Some None /\ cf = Cont x) \/
  (exists r, nth_error (shr s) (nid v) = Some (Some r) /\ cf = Cont r).
Proof.
  intros n s cur cf v x Hn Hb H. unfold store_resolve_loop_body in H.
  ib H -> i1 Hi1. ib H -> n1 Hn1.
  pose proof (ix_nodes _ _ _ _ Hi1 Hn1) as E1. rewrite Hn in E1. injection E1 as <-.
  ib H -> i2 Hi2. ib H -> o Ho.
  pose proof (ix32 _ _ _ _ Hi2 Ho) as E2. unfold bnd in Hb. rewrite Hb in E2. injection E2 as <-.
  cbv iota in H. ib H -> o1 Ho1.
  pose proof (ix32 _ _ _ _ Hi2 Ho1) as E3.
  destruct o1 as [r|]; cbv iota in H; injection H as <-.
  - right. exists r. split; [exact E3 | reflexivity].
  - left. split; [exact E3 | reflexivity].
Qed.

Lemma resolve_loop : forall s, Inv s -> forall k i j vs, (length vs <= k)%nat -> Chain s i j vs -> Nb s j ->
  forall m n cur r, nid cur = i ->
  loop n (fun cur1 => store_resolve_loop_body m s cur1) cur = Ok r -> nid r = j.
Proof.
  intros s HI. induction k as [|k IH]; intros i j vs Hlen Hc Hnb m n cur r Hcur H;
    destruct n as [|n]; try discriminate; cbn [loop] in H;
    destruct (store_resolve_loop_body m s cur) as [cf|e] eqn:Eb; try discriminate;
    inversion Hc as [|i0 v x j0 vs0 Hn Hb Hc0 E]; subst.
  - assert (Nb s (nid cur)) as Hnb' by exact Hnb.
    rewrite (body_done _ _ _ _ Hnb' Eb) in H. injection H as <-. reflexivity.
  - simpl in Hlen. lia.
  - assert (Nb s (nid cur)) as Hnb' by exact Hnb.
    rewrite (body_done _ _ _ _ Hnb' Eb) in H. injection H as <-. reflexivity.
  - destruct (body_cont _ _ _ _ _ _ Hn Hb Eb) as [(_ & ->) | (r0 & Hr0 & ->)].
    + exact (IH _ _ vs0 ltac:(simpl in Hlen; lia) Hc0 Hnb m n x r eq_refl H).
    + destruct (inv_short _ HI _ _ Hr0) as (x1 & vs1 & Hb1 & Hc1).
      rewrite Hb in Hb1. injection Hb1 as <-.
      destruct (chain_stuck _ _ _ _ Hc1 _ _ Hc0 Hnb) as (us & Hus & Hl).
      exact (IH _ _ us ltac:(simpl in Hlen; lia) Hus Hnb m n r0 r eq_refl H).
Qed.

Lemma resolve_spec : forall n s id r T, Inv s -> Rep s (nid id) T ->
  store_resolve n s id = Ok r ->
  exists vs, Chain s (nid id) (nid r) vs /\ Nb s (nid r) /\ Rep s (nid r) T.
Proof.
  intros n s id r T HI HR H. unfold store_resolve in H. ib H -> m Hm.
  destruct (rep_chain _ _ _ HR) as (j & vs & Hc & Hnb & Hj).
  assert (Hr : nid r = j).
  { injection H as Hmr. subst m. exact (resolve_loop s HI _ _ _ _ (le_n _) Hc Hnb n n id r eq_refl Hm). }
  rewrite Hr. exists vs. auto.
Qed.

Lemma rep_term : forall s i T, Nb s i -> Rep s i T ->
  (exists b, nth_error (nodes s) i = Some (Node_Base b) /\ T = base_typ b) \/
  (exists a r A R, nth_error (nodes s) i = Some (Node_Fun a r) /\ T = typ_Arrow A R /\
     Rep s (nid a) A /\ Rep s (nid r) R) \/
  (exists w, nth_error (nodes s) i = Some (Node_Var w) /\ nth_error (bnd s) (nid w) = Some None /\
     T = typ_Var (nm (nid w))).
Proof.
  intros s i T [nd [Hnd Hb]] H. inversion H; subst.
  - left. exists b. auto.
  - right; left. exists a, r, A, R. auto.
  - right; right. exists v. auto.
  - rewrite H0 in Hnd. injection Hnd as <-. simpl in Hb. rewrite Hb in H1. discriminate.
Qed.

Lemma rep_det : forall s i T, Rep s i T -> forall T', Rep s i T' -> T = T'.
Proof.
  intros s i T H. induction H as [i b Hn | i a r A R Hn Ha IHa Hr IHr | i v Hn Hb | i v x T Hn Hb Hr IH];
    intros T' H';
    inversion H' as [i' b' Hn' | i' a' r' A' R' Hn' Ha' Hr' | i' v' Hn' Hb' | i' v' x' T0 Hn' Hb' Hr'];
    subst; rewrite Hn in Hn'; try discriminate; inversion Hn'; subst.
  - reflexivity.
  - rewrite (IHa _ Ha'), (IHr _ Hr'). reflexivity.
  - reflexivity.
  - rewrite Hb in Hb'. discriminate.
  - rewrite Hb in Hb'. discriminate.
  - rewrite Hb in Hb'. inversion Hb'; subst. exact (IH _ Hr').
Qed.

Lemma rep_of_chain : forall s i j vs, Chain s i j vs -> forall T, Rep s j T -> Rep s i T.
Proof.
  intros s i j vs H. induction H as [i | i v x j vs Hn Hb Hc IH]; intros T HR.
  - exact HR.
  - eapply RBound; eauto.
Qed.

Lemma chain_ext : forall s s' i j vs, Chain s i j vs ->
  nodes s' = nodes s ->
  (forall v x, nth_error (bnd s) v = Some (Some x) -> nth_error (bnd s') v = Some (Some x)) ->
  Chain s' i j vs.
Proof.
  intros s s' i j vs H Hn Hb. induction H as [i | i v x j vs Hn0 Hb0 Hc IH].
  - constructor.
  - eapply CStep; [rewrite Hn; exact Hn0 | exact (Hb _ _ Hb0) | exact IH].
Qed.

(** * Substitutions and store extension *)

Fixpoint sbs (g : atom -> typ) (T : typ) : typ :=
  match T with
  | typ_Arrow A B => typ_Arrow (sbs g A) (sbs g B)
  | typ_Var a => g a
  | _ => T
  end.

Fixpoint vars (T : typ) : list atom :=
  match T with
  | typ_Arrow A B => vars A ++ vars B
  | typ_Var a => [a]
  | _ => []
  end.

Lemma sbs_fix : forall g T, (forall a, In a (vars T) -> g a = typ_Var a) -> sbs g T = T.
Proof.
  intros g T. induction T; intros H; simpl in *; try reflexivity.
  - rewrite IHT1, IHT2; [reflexivity | |].
    + intros a Ha. apply H. apply in_or_app. right. exact Ha.
    + intros a Ha. apply H. apply in_or_app. left. exact Ha.
  - apply H. left. reflexivity.
Qed.

Lemma sbs_comp : forall g1 g2 T, sbs g2 (sbs g1 T) = sbs (fun a => sbs g2 (g1 a)) T.
Proof.
  intros g1 g2 T. induction T; simpl; try reflexivity. rewrite IHT1, IHT2. reflexivity.
Qed.

Lemma sbs_base : forall g b, sbs g (base_typ b) = base_typ b.
Proof. intros g b. destruct b; reflexivity. Qed.

Definition Ext (s s' : Store_t) : Prop :=
  nodes s' = nodes s /\
  (forall v x, nth_error (bnd s) v = Some (Some x) -> nth_error (bnd s') v = Some (Some x)) /\
  exists g, forall i T, Rep s i T -> Rep s' i (sbs g T).

Lemma ext_refl : forall s, Ext s s.
Proof.
  intros s. split; [reflexivity|]. split; [auto|].
  exists typ_Var. intros i T H.
  assert (E : sbs typ_Var T = T).
  { apply sbs_fix. intros a _. reflexivity. }
  rewrite E. exact H.
Qed.

Lemma ext_trans : forall s s' s'', Ext s s' -> Ext s' s'' -> Ext s s''.
Proof.
  intros s s' s'' (Hn & Hb & g1 & H1) (Hn' & Hb' & g2 & H2).
  split; [congruence|]. split; [auto|].
  exists (fun a => sbs g2 (g1 a)). intros i T H.
  rewrite <- sbs_comp. apply H2. apply H1. exact H.
Qed.

Lemma ext_rep : forall s s' i T, Ext s s' -> Rep s i T -> exists T', Rep s' i T'.
Proof. intros s s' i T (_ & _ & g & H) HR. exists (sbs g T). apply H. exact HR. Qed.

Lemma rep_same : forall s s', nodes s' = nodes s -> bnd s' = bnd s ->
  forall i T, Rep s i T -> Rep s' i T.
Proof.
  intros s s' Hn Hb i T H. induction H.
  - constructor. rewrite Hn. assumption.
  - econstructor; [rewrite Hn; eassumption | eassumption | eassumption].
  - econstructor; rewrite ?Hn, ?Hb; eassumption.
  - econstructor; [rewrite Hn; eassumption | rewrite Hb; eassumption | eassumption].
Qed.

Lemma ext_same : forall s s', nodes s' = nodes s -> bnd s' = bnd s -> Ext s s'.
Proof.
  intros s s' Hn Hb. split; [exact Hn|]. split; [rewrite Hb; auto|].
  exists typ_Var. intros i T H.
  assert (E : sbs typ_Var T = T).
  { apply sbs_fix. intros a _. reflexivity. }
  rewrite E. exact (rep_same _ _ Hn Hb _ _ H).
Qed.

Lemma bnd_pres : forall s s', bnd s' = bnd s -> forall v x,
  nth_error (bnd s) v = Some (Some x) -> nth_error (bnd s') v = Some (Some x).
Proof. intros s s' Hb v x H. rewrite Hb. exact H. Qed.

Lemma inv_same : forall s s', nodes s' = nodes s -> bnd s' = bnd s -> bat s' = bat s ->
  shr s' = shr s -> (length (trl s) <= length (trl s'))%nat -> Inv s -> Inv s'.
Proof.
  intros s s' Hn Hb Ha Hs Ht HI. split.
  - intros i j v w H1 H2 E. rewrite Hn in H1, H2. exact (inv_var_inj _ HI _ _ _ _ H1 H2 E).
  - intros v x H. rewrite Hb in H. destruct (inv_bound_at _ HI _ _ H) as (t & Ht' & Hlt).
    exists t. split; [rewrite Ha; exact Ht'|]. lia.
  - intros v r H. rewrite Hs in H. destruct (inv_short _ HI _ _ H) as (x & vs & Hx & Hc).
    exists x, vs. split; [rewrite Hb; exact Hx|].
    exact (chain_ext _ _ _ _ _ Hc Hn (bnd_pres _ _ Hb)).
Qed.

Lemma nb_same : forall s s' j, nodes s' = nodes s -> bnd s' = bnd s -> Nb s j -> Nb s' j.
Proof. intros s s' j Hn Hb [nd [H1 H2]]. exists nd. rewrite Hn, Hb. auto. Qed.

Lemma lu_eq : forall {A} (l : list A) k x a, nth_error l k = Some x -> nth_error (list_update l k a) k = Some a.
Proof.
  intros A l. induction l as [|y l IH]; intros k x a H; destruct k; simpl in *.
  - discriminate.
  - discriminate.
  - reflexivity.
  - exact (IH _ _ _ H).
Qed.

Lemma lu_ne : forall {A} (l : list A) k m a, m <> k -> nth_error (list_update l k a) m = nth_error l m.
Proof.
  intros A l. induction l as [|y l IH]; intros k m a H.
  - destruct k, m; reflexivity.
  - destruct k, m; simpl.
    + exfalso. apply H. reflexivity.
    + reflexivity.
    + reflexivity.
    + apply IH. intro E. apply H. f_equal. exact E.
Qed.

Lemma lu_len : forall {A} (l : list A) k a, length (list_update l k a) = length l.
Proof. intros. apply length_list_update. Qed.

(** * [occurs] *)

Lemma nid_inj : forall x y : u32, nid x = nid y -> to_Z x = to_Z y.
Proof.
  intros [x [Hx Hx2]] [y [Hy Hy2]] H. unfold nid in H. simpl in *.
  unfold scalar_min, u32_min in *. simpl in *.
  apply Z2Nat.inj in H; auto.
Qed.

Lemma occurs_spec_aux : forall n,
  (forall s var ty fuel T, Inv s -> Rep s (nid ty) T ->
     store_occurs n s var ty fuel = Ok (Core_result_Result_Ok false) ->
     ~ In (nm (nid var)) (vars T)) /\
  (forall s var a b fuel A B, Inv s -> Rep s (nid a) A -> Rep s (nid b) B ->
     store_occurs_either n s var a b fuel = Ok (Core_result_Result_Ok false) ->
     ~ In (nm (nid var)) (vars A ++ vars B)).
Proof.
  induction n as [|n IH]; [split; intros; discriminate|].
  destruct IH as [IHo IHe]. split.
  - intros s var ty fuel T HI HR H. cbn [store_occurs] in H.
    destruct (fuel s= 0%u32) eqn:Ef; [discriminate|].
    ib H -> ty1 Hty1.
    destruct (resolve_spec _ _ _ _ _ HI HR Hty1) as (vs & _ & Hnb & HR1).
    ib H -> nd Hnd. pose proof (node_get _ _ _ Hnd) as E.
    destruct (rep_term _ _ _ Hnb HR1)
      as [(b & Hb & ->) | [(a & r & A & R & Hb & -> & Ha & Hr) | (w & Hb & Hw & ->)]];
      rewrite Hb in E; injection E as <-.
    + destruct b; simpl; intros [].
    + ib H -> i Hi. simpl. exact (IHe _ _ _ _ _ _ _ HI Ha Hr H).
    + cbv iota in H. injection H as H. simpl. intros [E|[]].
      apply nm_inj in E. apply eqb_false in H. apply H. apply nid_inj. exact E.
  - intros s var a b fuel A B HI HA HB H. cbn [store_occurs_either] in H.
    ib H -> r Hr. destruct r as [b1|e]; cbv iota in H; [|discriminate].
    destruct b1; [discriminate|].
    intro Hin. apply in_app_or in Hin as [Hin|Hin].
    + exact (IHo _ _ _ _ _ HI HA Hr Hin).
    + exact (IHo _ _ _ _ _ HI HB H Hin).
Qed.

(** * [compress] *)

Lemma inv_short_set : forall s s' (var x : u32) vs (root : u32), Inv s ->
  nodes s' = nodes s -> bnd s' = bnd s -> bat s' = bat s -> trl s' = trl s ->
  shr s' = list_update (shr s) (nid var) (Some root) ->
  (exists o, nth_error (shr s) (nid var) = Some o) ->
  nth_error (bnd s) (nid var) = Some (Some x) -> Chain s (nid x) (nid root) vs -> Inv s'.
Proof.
  intros s s' var x vs root HI Hn Hb Ha Ht Hs [o Ho] Hv Hc. split.
  - intros i j v w H1 H2 E. rewrite Hn in H1, H2. exact (inv_var_inj _ HI _ _ _ _ H1 H2 E).
  - intros v y H. rewrite Hb in H. destruct (inv_bound_at _ HI _ _ H) as (t & Ht' & Hlt).
    exists t. split; [rewrite Ha; exact Ht'|]. rewrite Ht. exact Hlt.
  - intros k r Hk. rewrite Hs in Hk.
    assert (Hch : forall y z ws, Chain s y z ws -> Chain s' y z ws).
    { intros y z ws Hc'.
      exact (chain_ext _ _ _ _ _ Hc' Hn (bnd_pres _ _ Hb)). }
    destruct (Nat.eq_dec k (nid var)) as [->|Hne].
    + rewrite (lu_eq _ _ _ _ Ho) in Hk. injection Hk as <-.
      exists x, vs. split; [rewrite Hb; exact Hv | exact (Hch _ _ _ Hc)].
    + rewrite (lu_ne _ _ _ _ Hne) in Hk. destruct (inv_short _ HI _ _ Hk) as (x1 & vs1 & Hx1 & Hc1).
      exists x1, vs1. split; [rewrite Hb; exact Hx1 | exact (Hch _ _ _ Hc1)].
Qed.

Lemma compress_loop : forall k s root, Inv s -> Nb s (nid root) ->
  forall cur vs, (length vs <= k)%nat -> Chain s (nid cur) (nid root) vs ->
  forall m n s', loop n (fun '(self1, root1, cur1) => store_compress_loop_body m self1 root1 cur1)
                   (s, root, cur) = Ok s' ->
  Inv s' /\ nodes s' = nodes s /\ bnd s' = bnd s /\ bat s' = bat s /\ trl s' = trl s.
Proof.
  induction k as [|k IH]; intros s root HI Hnb cur vs Hlen Hc m n s' H;
    destruct n as [|n]; try discriminate; cbn [loop] in H;
    destruct (store_compress_loop_body m s root cur) as [cf|e] eqn:Eb; try discriminate;
    unfold store_compress_loop_body in Eb;
    destruct (cur s<> root) eqn:Ene; cbv iota in Eb.
  - inversion Hc as [|i0 v x j0 vs0 Hn Hb Hc0 E]; subst.
    + match goal with Hq : nid cur = nid root |- _ => unfold scalar_neqb in Ene;
        rewrite (nid_inj _ _ Hq), Z.eqb_refl in Ene; discriminate end.
    + simpl in Hlen. lia.
  - injection Eb as <-. cbv iota in H. injection H as <-. refine (conj HI _). repeat split; reflexivity.
  - inversion Hc as [|i0 v x j0 vs0 Hn Hb Hc0 E]; subst.
    + match goal with Hq : nid cur = nid root |- _ => unfold scalar_neqb in Ene;
        rewrite (nid_inj _ _ Hq), Z.eqb_refl in Ene; discriminate end.
    + ib Eb -> i Hi. ib Eb -> n1 Hn1.
      pose proof (ix_nodes _ _ _ _ Hi Hn1) as E1. rewrite Hn in E1. injection E1 as <-. cbv iota in Eb.
      ib Eb -> i1 Hi1. ib Eb -> o Ho.
      pose proof (ix32 _ _ _ _ Hi1 Ho) as E2. unfold bnd in Hb. rewrite Hb in E2. injection E2 as <-.
      cbv iota in Eb. ib Eb -> o1 Ho1. pose proof (ix32 _ _ _ _ Hi1 Ho1) as E3.
      ib Eb -> cur1 Hcur1. ib Eb -> p Hp. destruct p as [y f]. cbv iota in Eb. cbv zeta in Eb.
      injection Eb as <-. cbv iota in H.
      destruct (index_mut_ok _ _ _ _ Hp) as [Hy Hf].
      rewrite (cast_nat _ _ Hi1) in Hy, Hf.
      assert (Hchain : exists us, Chain s (nid cur1) (nid root) us /\ (length us <= length vs0)%nat).
      { destruct o1 as [far|]; cbv iota in Hcur1; injection Hcur1 as <-.
        - destruct (inv_short _ HI _ _ E3) as (x1 & vs1 & Hb1 & Hc1).
          unfold bnd in Hb1. rewrite Hb in Hb1. injection Hb1 as <-.
          destruct (chain_stuck _ _ _ _ Hc1 _ _ Hc0 Hnb) as (us & Hus & Hl).
          exists us. split; [exact Hus | lia].
        - exists vs0. split; [exact Hc0 | lia]. }
      destruct Hchain as (us & Hus & Hlus).
      lazymatch type of H with loop _ _ (?s1, _, _) = _ => remember s1 as s1' eqn:Es1 end.
      assert (Hn1' : nodes s1' = nodes s) by (rewrite Es1; reflexivity).
      assert (Hb1' : bnd s1' = bnd s) by (rewrite Es1; reflexivity).
      assert (Ha1' : bat s1' = bat s) by (rewrite Es1; reflexivity).
      assert (Ht1' : trl s1' = trl s) by (rewrite Es1; reflexivity).
      assert (Hs1' : shr s1' = list_update (shr s) (nid v) (Some root)) by (rewrite Es1; apply Hf).
      assert (HI1 : Inv s1').
      { refine (inv_short_set _ _ _ _ _ _ HI Hn1' Hb1' Ha1' Ht1' Hs1' _ Hb Hc0).
        exists o1. exact E3. }
      assert (Hnb1 : Nb s1' (nid root)) by exact (nb_same _ _ _ Hn1' Hb1' Hnb).
      assert (Hus1 : Chain s1' (nid cur1) (nid root) us).
      { exact (chain_ext _ _ _ _ _ Hus Hn1' (bnd_pres _ _ Hb1')). }
      destruct (IH _ _ HI1 Hnb1 _ us ltac:(simpl in Hlen; lia) Hus1 m n s' H) as (HI' & Hn' & Hb' & Ha' & Ht').
      refine (conj HI' _). repeat split; congruence.
  - injection Eb as <-. cbv iota in H. injection H as <-. refine (conj HI _). repeat split; reflexivity.
Qed.

Lemma resolve_compress_spec : forall n s id r s1 T, Inv s -> Rep s (nid id) T ->
  store_resolve_compress n s id = Ok (r, s1) ->
  Inv s1 /\ nodes s1 = nodes s /\ bnd s1 = bnd s /\ bat s1 = bat s /\ trl s1 = trl s /\
  exists vs, Chain s (nid id) (nid r) vs /\ Nb s (nid r) /\ Rep s (nid r) T.
Proof.
  intros n s id r s1 T HI HR H. unfold store_resolve_compress in H.
  ib H -> root Hroot. ib H -> s2 Hs2. injection H as <- <-.
  destruct (resolve_spec _ _ _ _ _ HI HR Hroot) as (vs & Hc & Hnb & HR1).
  destruct (compress_loop (length vs) s root HI Hnb id vs (le_n _) Hc n n s2 Hs2)
    as (HI' & Hn & Hb & Ha & Ht).
  refine (conj HI' (conj Hn (conj Hb (conj Ha (conj Ht _))))). exists vs. auto.
Qed.

(** * [require_eq] *)

Definition Frame (s s' : Store_t) : Prop :=
  nodes s' = nodes s /\ bnd s' = bnd s /\ bat s' = bat s /\ shr s' = shr s /\
  (length (trl s) <= length (trl s'))%nat.

Lemma frame_refl : forall s, Frame s s.
Proof. intros. repeat split; auto. Qed.

Lemma frame_trans : forall s s' s'', Frame s s' -> Frame s' s'' -> Frame s s''.
Proof.
  intros s s' s'' (a & b & c & e & d) (a' & b' & c' & e' & d').
  repeat split; try congruence; lia.
Qed.

Lemma require_eq_spec : forall n s ty fuel s' T, Inv s -> Rep s (nid ty) T ->
  store_require_eq n s ty fuel = Ok (Core_result_Result_Ok tt, s') -> Frame s s'.
Proof.
  induction n as [|n IH]; [intros; discriminate|].
  intros s ty fuel s' T HI HR H. cbn [store_require_eq] in H.
  destruct (fuel s= 0%u32) eqn:Ef; [discriminate|].
  ib H -> ty1 Hty1.
  destruct (resolve_spec _ _ _ _ _ HI HR Hty1) as (vs & _ & Hnb & HR1).
  ib H -> nd Hnd. pose proof (node_get _ _ _ Hnd) as E.
  destruct (rep_term _ _ _ Hnb HR1)
    as [(b & Hb & ->) | [(a & r & A & R & Hb & -> & Ha & Hr) | (w & Hb & Hw & ->)]];
    rewrite Hb in E; injection E as <-; cbv iota in H.
  - injection H as <-. apply frame_refl.
  - discriminate.
  - ib H -> so Hso. ib H -> bb Hbb. destruct bb; [|injection H as <-; apply frame_refl].
    cbv zeta in H. ib H -> u Hu. ib H -> i Hi. ib H -> p Hp. destruct p as [x f]. cbv iota in H.
    ib H -> v Hv. cbv zeta in H. injection H as <-.
    pose proof (push_ok _ _ _ Hv) as Ht.
    repeat split; try reflexivity.
    unfold trl. simpl. rewrite Ht, length_app. simpl. lia.
Qed.

(** * [bind] *)

Definition bind_commit (self : Store_t) (var : VarId_t) (ty : NodeId_t) :
  result ((core_result_Result_t unit UnifyError_t) * Store_t) :=
  let i1 := alloc_vec_Vec_len self.(store_trail) in
  _ <- check_room i1;
  let i1 := alloc_vec_Vec_len self.(store_trail) in
  i2 <- scalar_cast U32 Usize var;
  p <- alloc_vec_Vec_index_mut (core_slice_index_SliceIndexUsizeSliceInst u32)
         self.(store_bound_at) i2;
  let (_, index_mut_back) := p in
  i3 <- scalar_cast Usize U32 i1;
  p1 <- alloc_vec_Vec_index_mut
          (core_slice_index_SliceIndexUsizeSliceInst (option NodeId_t)) self.(store_binding) i2;
  let (_, index_mut_back1) := p1 in
  v <- alloc_vec_Vec_push self.(store_trail) (TrailEntry_Bound var);
  let v1 := index_mut_back1 (Some ty) in
  let v2 := index_mut_back i3 in
  Ok (Core_result_Result_Ok tt,
    {|
      store_nodes := self.(store_nodes);
      store_binding := v1;
      store_bound_at := v2;
      store_sorts := self.(store_sorts);
      store_shortcut := self.(store_shortcut);
      store_shortcuts_made := self.(store_shortcuts_made);
      store_trail := v;
      store_yes := self.(store_yes);
      store_no := self.(store_no)
    |}).

Lemma bind_commit_spec : forall s var ty s', Inv s -> nth_error (bnd s) (nid var) = Some None ->
  bind_commit s var ty = Ok (Core_result_Result_Ok tt, s') ->
  nodes s' = nodes s /\ bnd s' = list_update (bnd s) (nid var) (Some ty) /\
  (exists o, nth_error (bnd s) (nid var) = Some o) /\ Inv s'.
Proof.
  intros s var ty s' HI Hnone H. unfold bind_commit in H. cbv zeta in H.
  ib H -> u Hu. ib H -> i2 Hi2. ib H -> p Hp. destruct p as [x f]. cbv iota in H.
  ib H -> i3 Hi3. ib H -> p1 Hp1. destruct p1 as [x1 f1]. cbv iota in H.
  ib H -> v Hv. cbv zeta in H. injection H as <-.
  destruct (index_mut_ok _ _ _ _ Hp) as [Hx Hf].
  destruct (index_mut_ok _ _ _ _ Hp1) as [Hx1 Hf1].
  rewrite (cast_nat _ _ Hi2) in Hx, Hf, Hx1, Hf1.
  pose proof (push_ok _ _ _ Hv) as Ht.
  pose proof (cast_back _ _ Hi3) as Hi3v.
  assert (Hbat' : bat {| store_nodes := s.(store_nodes); store_binding := f1 (Some ty);
     store_bound_at := f i3; store_sorts := s.(store_sorts);
     store_shortcut := s.(store_shortcut); store_shortcuts_made := s.(store_shortcuts_made); store_trail := v;
     store_yes := s.(store_yes); store_no := s.(store_no) |} = list_update (bat s) (nid var) i3)
    by (unfold bat; simpl; apply Hf).
  assert (Hbnd' : bnd {| store_nodes := s.(store_nodes); store_binding := f1 (Some ty);
     store_bound_at := f i3; store_sorts := s.(store_sorts);
     store_shortcut := s.(store_shortcut); store_shortcuts_made := s.(store_shortcuts_made); store_trail := v;
     store_yes := s.(store_yes); store_no := s.(store_no) |} = list_update (bnd s) (nid var) (Some ty))
    by (unfold bnd; simpl; apply Hf1).
  assert (Htrl' : trl {| store_nodes := s.(store_nodes); store_binding := f1 (Some ty);
     store_bound_at := f i3; store_sorts := s.(store_sorts);
     store_shortcut := s.(store_shortcut); store_shortcuts_made := s.(store_shortcuts_made); store_trail := v;
     store_yes := s.(store_yes); store_no := s.(store_no) |} = trl s ++ [TrailEntry_Bound var])
    by (unfold trl; simpl; exact Ht).
  refine (conj eq_refl (conj Hbnd' (conj _ _))); [eauto|].
  split.
  - intros i j v0 w H1 H2 E. exact (inv_var_inj _ HI _ _ _ _ H1 H2 E).
  - intros k y Hk. rewrite Hbnd' in Hk. rewrite Hbat', Htrl'. rewrite length_app. simpl.
    destruct (Nat.eq_dec k (nid var)) as [->|Hne].
    + exists i3. split; [apply (lu_eq _ _ _ _ Hx)|].
      rewrite Hi3v. rewrite len_Z. unfold trl. lia.
    + rewrite (lu_ne _ _ _ _ Hne) in Hk. destruct (inv_bound_at _ HI _ _ Hk) as (t & Ht0 & Hlt).
      exists t. split; [rewrite (lu_ne _ _ _ _ Hne); exact Ht0 | lia].
  - intros k r Hk. unfold shr in Hk. simpl in Hk.
    destruct (inv_short _ HI _ _ Hk) as (xs & vss & Hxs & Hcs).
    assert (Hne : k <> nid var) by (intro E; rewrite E in Hxs; rewrite Hnone in Hxs; discriminate).
    exists xs, vss. split; [rewrite Hbnd', (lu_ne _ _ _ _ Hne); exact Hxs|].
    eapply chain_ext; [exact Hcs | reflexivity |]. intros v0 y0 Hv0. rewrite Hbnd'.
    assert (Hne' : v0 <> nid var) by (intro E; rewrite E in Hv0; rewrite Hnone in Hv0; discriminate).
    rewrite (lu_ne _ _ _ _ Hne'). exact Hv0.
Qed.

Lemma bind_spec : forall n s var ty fuel s' T, Inv s -> nth_error (bnd s) (nid var) = Some None ->
  Rep s (nid ty) T ->
  store_bind n s var ty fuel = Ok (Core_result_Result_Ok tt, s') ->
  Inv s' /\ nodes s' = nodes s /\ bnd s' = list_update (bnd s) (nid var) (Some ty) /\
  ~ In (nm (nid var)) (vars T).
Proof.
  intros n s var ty fuel s' T HI Hnone HR H. unfold store_bind in H.
  destruct (fuel s= 0%u32) eqn:Ef; [discriminate|].
  ib H -> i Hi. ib H -> r Hr. destruct r as [b|e]; cbv iota in H; [|discriminate].
  destruct b; [discriminate|].
  pose proof (proj1 (occurs_spec_aux n) _ _ _ _ _ HI HR Hr) as Hocc.
  ib H -> so Hso. ib H -> bb Hbb. destruct bb.
  - ib H -> p Hp. destruct p as [r1 s1]. cbv iota in H. destruct r1; [|discriminate].
    destruct u. cbv iota in H.
    pose proof (require_eq_spec _ _ _ _ _ _ HI HR Hp) as (Hn1 & Hb1 & Ha1 & Hs1 & Ht1).
    pose proof (inv_same _ _ Hn1 Hb1 Ha1 Hs1 Ht1 HI) as HI1.
    assert (Hc : bind_commit s1 var ty = Ok (Core_result_Result_Ok tt, s')) by exact H.
    destruct (bind_commit_spec _ _ _ _ HI1 (eq_trans (f_equal (fun l => nth_error l (nid var)) Hb1) Hnone) Hc) as (Hn & Hb & _ & HI').
    rewrite Hn1 in Hn. rewrite Hb1 in Hb. auto.
  - assert (Hc : bind_commit s var ty = Ok (Core_result_Result_Ok tt, s')) by exact H.
    destruct (bind_commit_spec _ _ _ _ HI Hnone Hc) as (Hn & Hb & _ & HI'). auto.
Qed.

Definition gbind (k : nat) (T0 : typ) : atom -> typ :=
  fun a => if Atom.eq_dec a (nm k) then T0 else typ_Var a.

Lemma gbind_hit : forall k T0, gbind k T0 (nm k) = T0.
Proof. intros. unfold gbind. destruct (Atom.eq_dec (nm k) (nm k)); [reflexivity | contradiction]. Qed.

Lemma gbind_miss : forall k T0 a, a <> nm k -> gbind k T0 a = typ_Var a.
Proof. intros. unfold gbind. destruct (Atom.eq_dec a (nm k)); [contradiction | reflexivity]. Qed.

Lemma rep_untouched : forall s s' k y,
  nodes s' = nodes s -> bnd s' = list_update (bnd s) k (Some y) ->
  nth_error (bnd s) k = Some None ->
  forall i T, Rep s i T -> ~ In (nm k) (vars T) -> Rep s' i T.
Proof.
  intros s s' k y Hn Hb Hk i T H.
  induction H as [i b Hn0 | i a r A R Hn0 Ha IHa Hr IHr | i v Hn0 Hb0 | i v x T Hn0 Hb0 Hr IH]; intros Hnin.
  - constructor. rewrite Hn. exact Hn0.
  - simpl in Hnin. econstructor; [rewrite Hn; exact Hn0 | apply IHa | apply IHr];
      intro Hin; apply Hnin; apply in_or_app; auto.
  - assert (Hne : nid v <> k).
    { intro E. apply Hnin. simpl. left. rewrite E. reflexivity. }
    econstructor; [rewrite Hn; exact Hn0|]. rewrite Hb, (lu_ne _ _ _ _ Hne). exact Hb0.
  - assert (Hne : nid v <> k).
    { intro E. rewrite E in Hb0. rewrite Hk in Hb0. discriminate. }
    econstructor; [rewrite Hn; exact Hn0 | rewrite Hb, (lu_ne _ _ _ _ Hne); exact Hb0 | exact (IH Hnin)].
Qed.

Lemma ext_bind : forall s s' k y T0,
  nodes s' = nodes s -> bnd s' = list_update (bnd s) k (Some y) ->
  nth_error (bnd s) k = Some None ->
  Rep s (nid y) T0 -> ~ In (nm k) (vars T0) ->
  Ext s s' /\ Rep s' (nid y) T0 /\
  forall i v, nth_error (nodes s) i = Some (Node_Var v) -> nid v = k -> Rep s' i T0.
Proof.
  intros s s' k y T0 Hn Hb Hk HR Hnin.
  pose proof (rep_untouched _ _ _ _ Hn Hb Hk _ _ HR Hnin) as HY.
  assert (Hhit : forall i v, nth_error (nodes s) i = Some (Node_Var v) -> nid v = k -> Rep s' i T0).
  { intros i v Hi E. econstructor; [rewrite Hn; exact Hi | | exact HY].
    rewrite E, Hb. exact (lu_eq _ _ _ _ Hk). }
  refine (conj _ (conj HY Hhit)).
  split; [exact Hn|]. split.
  - intros v x Hv. assert (Hne : v <> k) by (intro E; rewrite E in Hv; rewrite Hk in Hv; discriminate).
    rewrite Hb, (lu_ne _ _ _ _ Hne). exact Hv.
  - exists (gbind k T0). intros i T H.
    induction H as [i b Hn0 | i a r A R Hn0 Ha IHa Hr IHr | i v Hn0 Hb0 | i v x T Hn0 Hb0 Hr IH].
    + rewrite sbs_base. constructor. rewrite Hn. exact Hn0.
    + simpl. econstructor; [rewrite Hn; exact Hn0 | exact IHa | exact IHr].
    + simpl. destruct (Nat.eq_dec (nid v) k) as [E|Hne].
      * rewrite E, gbind_hit. exact (Hhit _ _ Hn0 E).
      * rewrite gbind_miss; [|intro E; apply Hne; exact (nm_inj _ _ E)].
        econstructor; [rewrite Hn; exact Hn0|]. rewrite Hb, (lu_ne _ _ _ _ Hne). exact Hb0.
    + assert (Hne : nid v <> k) by (intro E; rewrite E in Hb0; rewrite Hk in Hb0; discriminate).
      econstructor; [rewrite Hn; exact Hn0 | rewrite Hb, (lu_ne _ _ _ _ Hne); exact Hb0 | exact IH].
Qed.

Lemma bind_step : forall n s var ty fuel s' T0 xi, Inv s ->
  nth_error (nodes s) xi = Some (Node_Var var) ->
  nth_error (bnd s) (nid var) = Some None ->
  Rep s (nid ty) T0 ->
  store_bind n s var ty fuel = Ok (Core_result_Result_Ok tt, s') ->
  Inv s' /\ Ext s s' /\ Rep s' xi T0 /\ Rep s' (nid ty) T0.
Proof.
  intros n s var ty fuel s' T0 xi HI Hxi Hk HR H.
  destruct (bind_spec _ _ _ _ _ _ _ HI Hk HR H) as (HI' & Hn & Hb & Hnin).
  destruct (ext_bind _ _ _ _ _ Hn Hb Hk HR Hnin) as (HE & HY & Hhit).
  exact (conj HI' (conj HE (conj (Hhit xi var Hxi eq_refl) HY))).
Qed.

Lemma finish : forall s s' (a b a1 b1 : u32) va vb C,
  Chain s (nid a) (nid a1) va -> Chain s (nid b) (nid b1) vb ->
  Ext s s' -> Inv s' -> Rep s' (nid a1) C -> Rep s' (nid b1) C ->
  Inv s' /\ Ext s s' /\ exists C, Rep s' (nid a) C /\ Rep s' (nid b) C.
Proof.
  intros s s' a b a1 b1 va vb C Hca Hcb HE HI' Ha Hb.
  pose proof HE as (Hn & Hbn & _).
  refine (conj HI' (conj HE _)).
  exists C. split.
  - exact (rep_of_chain _ _ _ _ (chain_ext _ _ _ _ _ Hca Hn Hbn) _ Ha).
  - exact (rep_of_chain _ _ _ _ (chain_ext _ _ _ _ _ Hcb Hn Hbn) _ Hb).
Qed.

Lemma same_base_true : forall x y, same_base x y = Ok true -> x = y.
Proof. intros x y H. destruct x, y; simpl in H; try discriminate; reflexivity. Qed.

Lemma unify_ty_sound : forall n s a b fuel s' A B, Inv s -> Rep s (nid a) A -> Rep s (nid b) B ->
  store_unify_ty n s a b fuel = Ok (Core_result_Result_Ok tt, s') ->
  Inv s' /\ Ext s s' /\ exists C, Rep s' (nid a) C /\ Rep s' (nid b) C.
Proof.
  induction n as [|n IH]; [intros; discriminate|].
  intros s a b fuel s' A B HI HA HB H. cbn [store_unify_ty] in H.
  destruct (fuel s= 0%u32) eqn:Ef; [discriminate|].
  ib H -> p Hp. destruct p as [a1 s1]. cbv iota in H.
  ib H -> p1 Hp1. destruct p1 as [b1 s2]. cbv iota in H.
  destruct (resolve_compress_spec _ _ _ _ _ _ HI HA Hp)
    as (HI1 & Hn1 & Hb1 & Ha1 & Ht1 & va & Hca & Hnba & HA1).
  destruct (resolve_compress_spec _ _ _ _ _ _ HI1 (rep_same _ _ Hn1 Hb1 _ _ HB) Hp1)
    as (HI2 & Hn2 & Hb2 & Ha2 & Ht2 & vb & Hcb & Hnbb & HB1).
  assert (Hn : nodes s2 = nodes s) by congruence.
  assert (Hb : bnd s2 = bnd s) by congruence.
  assert (Hmain : Inv s' /\ Ext s2 s' /\ exists C, Rep s' (nid a) C /\ Rep s' (nid b) C).
  {
  pose proof (rep_same _ _ Hn Hb _ _ HA1) as HA1'.
  pose proof (rep_same _ _ Hn2 Hb2 _ _ HB1) as HB1'.
  pose proof (chain_ext _ _ _ _ _ Hca Hn (bnd_pres _ _ Hb)) as Hca'.
  pose proof (chain_ext _ _ _ _ _ Hcb Hn2 (bnd_pres _ _ Hb2)) as Hcb'.
  pose proof (nb_same _ _ _ Hn Hb Hnba) as Hnba'.
  pose proof (nb_same _ _ _ Hn2 Hb2 Hnbb) as Hnbb'.
  pose proof (rep_same _ _ Hn Hb _ _ HA) as HA'.
  pose proof (rep_same _ _ Hn Hb _ _ HB) as HB'.
  clear Hp Hp1 HI HI1 HA HB Hca Hcb HA1 HB1 Hnba Hnbb Hn1 Hb1 Ha1 Ht1 Hn2 Hb2 Ha2 Ht2.
  rename HI2 into HI. rename Hca' into Hca. rename Hcb' into Hcb. rename HA1' into HA1.
  rename HB1' into HB1. rename Hnba' into Hnba. rename Hnbb' into Hnbb.
  rename HA' into HA. rename HB' into HB.
  destruct (a1 s= b1) eqn:Eq; cbv iota in H.
  - injection H as <-. apply eqb_true in Eq.
    assert (E : nid a1 = nid b1) by (unfold nid; rewrite Eq; reflexivity).
    rewrite E in HA1. pose proof (rep_det _ _ _ HA1 _ HB1) as EAB. subst A.
    refine (conj HI (conj (ext_refl _) _)). exists B. auto.
  - ib H -> n2 Hn2. ib H -> n3 Hn3.
    pose proof (node_get _ _ _ Hn2) as E2. pose proof (node_get _ _ _ Hn3) as E3.
    destruct (rep_term _ _ _ Hnba HA1)
      as [(ba & Hna & ->) | [(a11 & r1 & A1 & R1 & Hna & -> & HA' & HR') | (v & Hna & Hv & ->)]];
    rewrite Hna in E2; injection E2 as <-;
    destruct (rep_term _ _ _ Hnbb HB1)
      as [(bb & Hnb & ->) | [(a2 & r2 & A2 & R2 & Hnb & -> & HA'' & HR'') | (w & Hnb & Hw & ->)]];
    rewrite Hnb in E3; injection E3 as <-; cbv iota in H.
    + (* Base, Base *)
      ib H -> b2 Hb2. destruct b2; [|discriminate]. injection H as <-.
      apply same_base_true in Hb2. subst bb.
      exact (finish _ _ _ _ _ _ _ _ _ Hca Hcb (ext_refl _) HI HA1 HB1).
    + discriminate.
    + (* Base, Var *)
      ib H -> i Hi.
      destruct (bind_step _ _ _ _ _ _ _ _ HI Hnb Hw HA1 H) as (HI' & HE & Hx & Hy).
      exact (finish _ _ _ _ _ _ _ _ _ Hca Hcb HE HI' Hy Hx).
    + discriminate.
    + (* Fun, Fun *)
      ib H -> i Hi. ib H -> p Hp. destruct p as [r0 sx]. cbv iota in H.
      destruct r0 as [u|e]; [|discriminate]. destruct u. cbv iota in H.
      destruct (IH _ _ _ _ _ _ _ HI HA' HA'' Hp) as (HI1 & HE1 & C1 & Hc1 & Hc1').
      destruct (ext_rep _ _ _ _ HE1 HR') as (R1' & HR1').
      destruct (ext_rep _ _ _ _ HE1 HR'') as (R2' & HR2').
      destruct (IH _ _ _ _ _ _ _ HI1 HR1' HR2' H) as (HI2 & HE2 & C2 & Hc2 & Hc2').
      pose proof (ext_trans _ _ _ HE1 HE2) as HE.
      destruct HE2 as (Hn2' & Hb2' & g & Hg).
      destruct HE as (Hn' & _).
      refine (finish _ _ _ _ _ _ _ _ (typ_Arrow (sbs g C1) C2) Hca Hcb (ext_trans _ _ _ HE1 (conj Hn2' (conj Hb2' (ex_intro _ g Hg)))) HI2 _ _).
      * econstructor; [rewrite Hn'; exact Hna | exact (Hg _ _ Hc1) | exact Hc2].
      * econstructor; [rewrite Hn'; exact Hnb | exact (Hg _ _ Hc1') | exact Hc2'].
    + (* Fun, Var *)
      ib H -> i Hi.
      destruct (bind_step _ _ _ _ _ _ _ _ HI Hnb Hw HA1 H) as (HI' & HE & Hx & Hy).
      exact (finish _ _ _ _ _ _ _ _ _ Hca Hcb HE HI' Hy Hx).
    + (* Var, Base *)
      ib H -> i Hi.
      destruct (bind_step _ _ _ _ _ _ _ _ HI Hna Hv HB1 H) as (HI' & HE & Hx & Hy).
      exact (finish _ _ _ _ _ _ _ _ _ Hca Hcb HE HI' Hx Hy).
    + (* Var, Fun *)
      ib H -> i Hi.
      destruct (bind_step _ _ _ _ _ _ _ _ HI Hna Hv HB1 H) as (HI' & HE & Hx & Hy).
      exact (finish _ _ _ _ _ _ _ _ _ Hca Hcb HE HI' Hx Hy).
    + (* Var, Var *)
      assert (Hdisj : (exists i, store_bind n s2 w a1 i = Ok (Core_result_Result_Ok tt, s')) \/
                      (exists i, store_bind n s2 v b1 i = Ok (Core_result_Result_Ok tt, s'))).
      { ib H -> so Hso. ib H -> b2 Hb2. destruct b2.
        - ib H -> sz Hsz. ib H -> b3 Hb3. destruct b3.
          + ib H -> i Hi. left. exists i. exact H.
          + ib H -> i Hi. right. exists i. exact H.
        - ib H -> i Hi. right. exists i. exact H. }
      destruct Hdisj as [[i Hbd]|[i Hbd]].
      * destruct (bind_step _ _ _ _ _ _ _ _ HI Hnb Hw HA1 Hbd) as (HI' & HE & Hx & Hy).
        exact (finish _ _ _ _ _ _ _ _ _ Hca Hcb HE HI' Hy Hx).
      * destruct (bind_step _ _ _ _ _ _ _ _ HI Hna Hv HB1 Hbd) as (HI' & HE & Hx & Hy).
        exact (finish _ _ _ _ _ _ _ _ _ Hca Hcb HE HI' Hx Hy).
  }
  destruct Hmain as (M1 & M2 & M3).
  exact (conj M1 (conj (ext_trans _ _ _ (ext_same _ _ Hn Hb) M2) M3)).
Qed.

(** * Soundness of [unify] on the base-and-function fragment *)

Lemma rep_teq : forall s i C, Rep s i C -> teq C C.
Proof.
  intros s i C H. induction H.
  - destruct b; constructor.
  - constructor; assumption.
  - constructor.
  - assumption.
Qed.

Theorem unify_sound : forall n s a b s' A B, Inv s -> Rep s (nid a) A -> Rep s (nid b) B ->
  store_unify n s a b = Ok (Core_result_Result_Ok tt, s') ->
  Inv s' /\ exists g,
    Rep s' (nid a) (sbs g A) /\ Rep s' (nid b) (sbs g B) /\ teq (sbs g A) (sbs g B).
Proof.
  intros n s a b s' A B HI HA HB H. unfold store_unify, store_unify_with_fuel in H.
  ib H -> mark Hm. ib H -> p Hp. destruct p as [r s1]. cbv iota in H.
  destruct r as [u|e]; [|discriminate]. destruct u. injection H as <-.
  destruct (unify_ty_sound _ _ _ _ _ _ _ _ HI HA HB Hp) as (HI' & HE & C & Hca & Hcb).
  destruct HE as (_ & _ & g & Hg).
  pose proof (rep_det _ _ _ (Hg _ _ HA) _ Hca) as Ea.
  pose proof (rep_det _ _ _ (Hg _ _ HB) _ Hcb) as Eb.
  refine (conj HI' (ex_intro _ g (conj (Hg _ _ HA) (conj (Hg _ _ HB) _)))).
  rewrite Ea, Eb. exact (rep_teq _ _ _ Hca).
Qed.
End Soundness.

(** * The hypotheses are satisfiable *)

Fixpoint build (k : nat) : list atom :=
  match k with
  | O => []
  | S k' => build k' ++ [Atom.fresh (build k')]
  end.

Lemma build_prefix : forall k m, exists l, build (m + k) = build k ++ l.
Proof.
  intros k m. induction m as [|m IH]; [exists []; rewrite app_nil_r; reflexivity|].
  destruct IH as [l IH]. exists (l ++ [Atom.fresh (build (m + k))]).
  simpl. rewrite IH. apply app_assoc.
Qed.

Lemma fresh_build_inj : forall i j : nat, (i < j)%nat -> Atom.fresh (build i) = Atom.fresh (build j) -> False.
Proof.
  intros i j Hlt E.
  destruct (build_prefix (S i) (j - S i)) as [l Hl].
  replace (j - S i + S i)%nat with j in Hl by lia.
  apply (Atom.fresh_not_in (build j)). rewrite <- E, Hl. simpl.
  apply in_or_app. left. apply in_or_app. right. left. reflexivity.
Qed.

Theorem nm_exists : exists nm : nat -> atom, forall i j, nm i = nm j -> i = j.
Proof.
  exists (fun i => Atom.fresh (build i)). intros i j E.
  destruct (lt_eq_lt_dec i j) as [[Hlt|Heq]|Hgt]; [| exact Heq | ].
  - exfalso. exact (fresh_build_inj _ _ Hlt E).
  - exfalso. exact (fresh_build_inj _ _ Hgt (eq_sym E)).
Qed.

Print Assumptions unify_sound.
Print Assumptions nm_exists.
