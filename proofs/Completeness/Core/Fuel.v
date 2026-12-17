(* Completeness of algorithm W, stage 7.5, part L0: fuel (docs/archive/phase7-proof-plan.md).

   W's recursion is indexed by fuel, and a run that exhausts it returns [None],
   so a completeness proof that composes the runs of several sub-calls needs
   one fuel that works for all of them.  [unify_t] and [unify_r] are monotone
   in it: a [Some] answer at fuel [f] is the same answer at every larger fuel,
   because nothing they do depends on the fuel but whether it runs out.

   W itself is not monotone, and neither are [coerce_dec], [unify_co],
   [unify_k] (whose two-mu case tries the bodies and falls back to unrolling)
   or [unify_mem]: each falls back to a second search when the first returns
   [None], and [None] also means "out of fuel", so a larger fuel can take the
   first search to a [Some] that replaces the fallback's.  What a completeness
   proof needs is the weaker, composable statement that a run is [Stable]: it
   gives the same [Some] at every fuel from some point on.  [Stable] is closed
   under conjunction and under a shift of the fuel, and [unify_coD_stable] says
   that a unifier success is a stable coercion-free [unify_coD] success, which
   is the only way the plain fragment (no [fold], [unfold], or method) ever
   calls it. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Defs.
Require Import Goat.Inference.Infer.
Require Import Goat.Inference.Held.Held.
Require Import Goat.Inference.ElaboratingW.
Require Import Goat.Inference.Elaboration.Elab.
Require Import Goat.Inference.Elaboration.Coerce.
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Import ListNotations.

(* ---- the plain unifier ---- *)

(* Types that [clash] unify at no fuel, so the entries [absent_clash] decides
   absent are decided so at every fuel. *)
Lemma bind_prop_scalar_none : forall D a T n, is_scalar_typ T = true -> sat_b D (D a) T = false ->
  bind_prop D a T n = None.
Proof.
  intros D a T n Hs Hn.
  destruct T; try discriminate Hs; clear Hs; unfold bind_prop, bind_prop0, occT;
    cbn [ftv_typ frv_typ ftv_live frv_live];
    rewrite ?AtomSetFacts.empty_b; rewrite ?AtomSetProperties.elements_empty;
    cbn [orb push_sort push_sort_r apT ap_typ sid idt idr];
    cbn [sat_b] in Hn; destruct (D a) eqn:Ek; cbn in Hn; try discriminate Hn; cbn;
    rewrite ?AtomSetFacts.empty_b; try reflexivity.
Qed.

Lemma bind_propD_scalar_none : forall D a T n, is_scalar_typ T = true -> sat_b D (D a) T = false ->
  bind_propD D a T n = None.
Proof.
  intros D a T n Hs Hn. unfold bind_propD.
  rewrite (bind_prop_scalar_none _ _ _ _ Hs Hn). unfold bind_prop_nf.
  destruct T; try discriminate Hs; reflexivity.
Qed.

Lemma clash_unify_tD : forall D A B, clash D A B = true -> forall g D' n, D' = D ->
  unify_tD g D' A B n = None.
Proof.
  intros D A B H g D' n ->. destruct g as [|g]; [ reflexivity | ].
  destruct A as [| | | | | A1 A2 | R | a | i | B1 | w A1 ];
    destruct B as [| | | | | B1' B2 | R' | b | i' | B2 | w' A1' ]; cbn [clash] in H;
    try discriminate H; cbn [unify_tD]; try reflexivity.
  all: try (apply bind_propD_scalar_none; apply Bool.andb_true_iff in H as [Hs Hn];
            [ exact Hs | apply Bool.negb_true_iff; exact Hn ]).
  all: try (cbn [head_code Nat.eqb negb] in H; discriminate H).
Qed.

Lemma absent_clash_tD_none : forall D m l P T T' R1 R2 p,
  absent_clash D m l P T T' R1 R2 = Some p -> forall g n, unify_tD g D T T' n = None.
Proof.
  intros D m l P T T' R1 R2 p H g n. unfold absent_clash in H.
  destruct P; try discriminate H; cbv zeta in H;
    destruct (clash D T T') eqn:Ec; [ | discriminate H | | discriminate H ];
    exact (clash_unify_tD D T T' Ec g D n eq_refl).
Qed.

Lemma clash_nfT : forall D D' A B, clash D (nfT D' A) (nfT D' B) = clash D A B.
Proof. intros D D' A B. destruct A, B; reflexivity. Qed.

Lemma absent_clash_tD_none_nf : forall D m l P T T' R1 R2 p,
  absent_clash D m l P T T' R1 R2 = Some p -> forall g n, unify_tD g D (nfT D T) (nfT D T') n = None.
Proof.
  intros D m l P T T' R1 R2 p H g n. unfold absent_clash in H.
  destruct P; try discriminate H; cbv zeta in H;
    destruct (clash D T T') eqn:Ec; [ | discriminate H | | discriminate H ];
    rewrite <- (clash_nfT D D) in Ec; exact (clash_unify_tD D _ _ Ec g D n eq_refl).
Qed.

(* A scrutinee's value at fuel [f] is its value at fuel [S f], one level at a
   time; [mono_run] walks the two unfoldings together. *)
Ltac mono_run IHt IHr :=
  repeat (
    match goal with
    | E : absent_clash ?D _ _ _ ?T ?T' _ _ = Some _ |- context [unify_tD ?g ?D ?T ?T' ?n] =>
        rewrite (absent_clash_tD_none _ _ _ _ _ _ _ _ _ E g n);
        cbv iota beta
    | E : absent_clash ?D _ _ _ ?T ?T' _ _ = Some _ |- context [unify_tD ?g ?D (nfT ?D ?T) (nfT ?D ?T') ?n] =>
        rewrite (absent_clash_tD_none_nf _ _ _ _ _ _ _ _ _ E g n);
        cbv iota beta
    | H : context [match ?x with _ => _ end] |- _ =>
        let E := fresh "E" in
        destruct x eqn:E;
        cbv iota beta in H |- *;
        try discriminate H;
        try rewrite E;
        try rewrite (IHt _ _ _ _ _ E);
        try rewrite (IHr _ _ _ _ _ E);
        cbv iota beta in H |- *
    end).

Lemma unify_mono_pair : forall f g, f <= g ->
  (forall D T1 T2 n r, unify_t f D T1 T2 n = Some r -> unify_t g D T1 T2 n = Some r) /\
  (forall D R1 R2 n r, unify_r f D R1 R2 n = Some r -> unify_r g D R1 R2 n = Some r).
Proof.
  induction f as [|f IH]; intros g Hle; [ split; intros; discriminate | ].
  destruct g as [|g]; [ lia | ]. apply le_S_n in Hle.
  destruct (IH g Hle) as [IHt IHr]. split.
  - intros D T1 T2 n r H.
    destruct T1, T2; cbn [unify_t] in H |- *; try discriminate H; try exact H;
      mono_run IHt IHr;
      first [ exact H | exact (IHt _ _ _ _ _ H) | exact (IHr _ _ _ _ _ H) ].
  - intros D R1 R2 n r H.
    destruct R1, R2; cbn [unify_r] in H |- *; try discriminate H; try exact H;
      mono_run IHt IHr;
      first [ exact H | exact (IHt _ _ _ _ _ H) | exact (IHr _ _ _ _ _ H) ].
Qed.

Lemma unify_t_mono : forall f g D T1 T2 n r, f <= g ->
  unify_t f D T1 T2 n = Some r -> unify_t g D T1 T2 n = Some r.
Proof. intros f g D T1 T2 n r Hle H. exact (proj1 (unify_mono_pair f g Hle) _ _ _ _ _ H). Qed.

Lemma unify_r_mono : forall f g D R1 R2 n r, f <= g ->
  unify_r f D R1 R2 n = Some r -> unify_r g D R1 R2 n = Some r.
Proof. intros f g D R1 R2 n r Hle H. exact (proj2 (unify_mono_pair f g Hle) _ _ _ _ _ H). Qed.

(* The unifier W calls reads rows at the kinding environment ([unify_tD]); on a
   tag group it hands the payload to the plain one, so its monotonicity leans on
   [unify_t_mono]. *)
Lemma unifyD_mono_pair : forall f g, f <= g ->
  (forall D T1 T2 n r, unify_tD f D T1 T2 n = Some r -> unify_tD g D T1 T2 n = Some r) /\
  (forall D R1 R2 n r, unify_rD f D R1 R2 n = Some r -> unify_rD g D R1 R2 n = Some r).
Proof.
  induction f as [|f IH]; intros g Hle; [ split; intros; discriminate | ].
  destruct g as [|g]; [ lia | ]. apply le_S_n in Hle.
  destruct (IH g Hle) as [IHt IHr]. split.
  - intros D T1 T2 n r H.
    destruct T1, T2; cbn [unify_tD] in H |- *; try discriminate H; try exact H;
      mono_run IHt IHr;
      first [ exact H | exact (IHt _ _ _ _ _ H) | exact (IHr _ _ _ _ _ H)
            | exact (unify_t_mono _ _ _ _ _ _ _ Hle H) ].
  - intros D R1 R2 n r H.
    destruct R1, R2; cbn [unify_rD] in H |- *; try discriminate H; try exact H;
      mono_run IHt IHr;
      first [ exact H | exact (IHt _ _ _ _ _ H) | exact (IHr _ _ _ _ _ H) ].
Qed.

Lemma unify_tD_mono : forall f g D T1 T2 n r, f <= g ->
  unify_tD f D T1 T2 n = Some r -> unify_tD g D T1 T2 n = Some r.
Proof. intros f g D T1 T2 n r Hle H. exact (proj1 (unifyD_mono_pair f g Hle) _ _ _ _ _ H). Qed.

Lemma unify_rD_mono : forall f g D R1 R2 n r, f <= g ->
  unify_rD f D R1 R2 n = Some r -> unify_rD g D R1 R2 n = Some r.
Proof. intros f g D R1 R2 n r Hle H. exact (proj2 (unifyD_mono_pair f g Hle) _ _ _ _ _ H). Qed.

(* ---- what stays true of the rest ---- *)

Lemma teq_dec_mono : forall f g D T T', f <= g ->
  teq_dec f D T T' = true -> teq_dec g D T T' = true.
Proof.
  intros f g D T T' Hle H. unfold teq_dec in H |- *.
  apply Bool.orb_true_iff in H as [H | H]; [ rewrite H; reflexivity | ].
  destruct (unify_t f D T T' 0) as [[[s D'] n']|] eqn:E; [ | discriminate ].
  rewrite (unify_t_mono f g _ _ _ _ _ Hle E). rewrite H. apply Bool.orb_true_r.
Qed.

(* [P] holds at every fuel from some point on. *)
Definition Stable (P : nat -> Prop) : Prop := exists f0, forall f, f0 <= f -> P f.

Lemma Stable_mono : forall (P Q : nat -> Prop),
  (forall f, P f -> Q f) -> Stable P -> Stable Q.
Proof. intros P Q HPQ [f0 H]. exists f0. intros f Hf. apply HPQ, H, Hf. Qed.

Lemma Stable_and : forall (P Q : nat -> Prop), Stable P -> Stable Q -> Stable (fun f => P f /\ Q f).
Proof.
  intros P Q [f1 H1] [f2 H2]. exists (Nat.max f1 f2). intros f Hf. split.
  - apply H1. eapply Nat.le_trans; [ apply Nat.le_max_l | exact Hf ].
  - apply H2. eapply Nat.le_trans; [ apply Nat.le_max_r | exact Hf ].
Qed.

(* A caller at fuel [S f] runs its sub-calls at [f]. *)
Definition Below (P : nat -> Prop) (f : nat) : Prop :=
  match f with O => False | S f' => P f' end.

Lemma Stable_below : forall (P : nat -> Prop), Stable P -> Stable (Below P).
Proof.
  intros P [f0 H]. exists (S f0). intros f Hf. destruct f as [|f]; [ lia | ].
  apply H. lia.
Qed.

Lemma Stable_const : forall P : Prop, P -> Stable (fun _ => P).
Proof. intros P H. exists 0. intros; exact H. Qed.

(* A fuel at which the unifier succeeds is a fuel from which it, and
   [unify_coD] through it, succeeds in the same way and without a coercion. *)
Lemma unify_tD_stable : forall f D T1 T2 n r,
  unify_tD f D T1 T2 n = Some r -> Stable (fun g => unify_tD g D T1 T2 n = Some r).
Proof. intros f D T1 T2 n r H. exists f. intros g Hg. exact (unify_tD_mono f g _ _ _ _ _ Hg H). Qed.

Lemma unify_rD_stable : forall f D R1 R2 n r,
  unify_rD f D R1 R2 n = Some r -> Stable (fun g => unify_rD g D R1 R2 n = Some r).
Proof. intros f D R1 R2 n r H. exists f. intros g Hg. exact (unify_rD_mono f g _ _ _ _ _ Hg H). Qed.

Lemma unify_coD_stable : forall f D T1 T2 n s D' n',
  unify_tD f D T1 T2 n = Some (s, D', n') ->
  Stable (fun g => unify_coD g D T1 T2 n = Some (s, D', nil, n')).
Proof.
  intros f D T1 T2 n s D' n' H. exists f. intros g Hg.
  unfold unify_coD. rewrite (unify_tD_mono f g _ _ _ _ _ Hg H). reflexivity.
Qed.

(* One construct, to show the pieces compose: an application whose two
   operands and whose unification each succeed from some fuel on succeeds from
   some fuel on. *)
Lemma infer_app_stable : forall D G e1 e2 n s1 D1 T1 n1 e1' H1 s2 D2 T2 n2 e2' H2 s3 D3 cs n3,
  Stable (fun f => infer f D G e1 n = Some (s1, D1, T1, n1, e1', H1)) ->
  Stable (fun f => infer f D1 (apC s1 G) e2 n1 = Some (s2, D2, T2, n2, e2', H2)) ->
  Stable (fun f => unify_coD f D2 (apT s2 T1) (typ_Arrow T2 (typ_Var (ea n2))) (S n2)
                     = Some (s3, D3, cs, n3)) ->
  Stable (fun f => infer f D G (e_app e1 e2) n =
    Some (scomp s3 (scomp s2 s1), D3, apT s3 (typ_Var (ea n2)), n3, e_app (coerce cs e1') e2',
          apH s3 (apH s2 H1) ++ apH s3 H2)).
Proof.
  intros D G e1 e2 n s1 D1 T1 n1 e1' H1 s2 D2 T2 n2 e2' H2 s3 D3 cs n3 St1 St2 St3.
  pose proof (Stable_below _ (Stable_and _ _ St1 (Stable_and _ _ St2 St3))) as H.
  eapply Stable_mono; [ | exact H ].
  intros [|f] Hf; [ contradiction | ]. destruct Hf as (E1 & E2 & E3).
  cbn [infer]. rewrite E1, E2, E3. reflexivity.
Qed.
