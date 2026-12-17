(* Methods in the iso calculus: worked examples (docs/archive/phase5-proof-plan.md,
   stage 3; ADR 0034, ADR 0037).  In goat source, with moved = 0 and x = 1:

     ball_methods = {x: 1, moved: program(self) do {...self, x: self.x + 1} done}
     ball_methods.moved()          # (unfold ball_methods).moved(ball_methods)
     step = program(p) do p.moved() done
     step(ball_methods)

   A method's receiver has the record's own recursive type
   P = mu t. {moved: (t) -> t; x: Int}.  Every [self.f] is [(unfold self).f]
   and a record returned as the receiver is [fold]ed.  [erase] gives back the
   source program, which is the claim of Inference/Elaboration/Elab.v: the folds and unfolds are
   the only difference.  Nothing here needs a rule the calculus lacks.

   The second half of the file marks the methods of the literal (a method
   field is [fs_meth]) and types it with [T_Obj], the shared-receiver rule of
   ADR 0034: every method of the literal takes the one receiver the literal
   itself determines, with a row for what a use adds.  [big = {...ball_methods, size: 10}]
   instantiates that row, and a literal with three methods shares one
   receiver among them.

   The accepted examples fail to compile if a rule is dropped; the rejected
   ones fail if the guard on recursion or the type of a field is weakened. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Literals.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.Subst.
Require Import Goat.Soundness.Sound.
Require Import Goat.Examples.RecursiveTypes.
Require Import Goat.Inference.Elaboration.Elab.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.SpreadRestrict.
Require Import Goat.Calculus.UnrollInv.
Require Import Stdlib.Lists.List.
Import ListNotations.
From Stdlib Require Import Lia.

Definition l_moved : label := 0.
Definition l_x : label := 1.

(* the unrolled receiver: P_body with P for the index *)
Definition P_row : row := row_Ext l_moved (typ_Arrow P P) (row_Ext l_x typ_Int row_Empty).

(* [moved]'s rest once [x] is taken out *)
Definition P_rest : row := row_Ext l_moved (typ_Arrow P P) row_Empty.

(* ---- the terms ---- *)

(* {...self, x: self.x + 1}, folded back into the receiver type *)
Definition bump (self : exp) : exp :=
  e_fold (e_spread (e_unfold self) l_x
            (e_bin (e_proj (e_unfold self) l_x) bop_add (e_num 1))).

Definition ball_methods : exp :=
  e_fold (e_rec (fs_cons l_moved (e_abs (bump (e_fvar_b 0)))
                   (fs_cons l_x (e_num 1) fs_nil))).

(* ball_methods.moved(), that is (unfold ball_methods).moved(ball_methods) *)
Definition ball_moved : exp := e_app (e_proj (e_unfold ball_methods) l_moved) ball_methods.

(* ball_methods.moved().x *)
Definition ball_moved_x : exp := e_proj (e_unfold ball_moved) l_x.

Definition step_m : exp := e_abs (e_app (e_proj (e_unfold (e_fvar_b 0)) l_moved) (e_fvar_b 0)).

(* ---- typing ---- *)

Lemma var_P : forall s, typing d_any ((s ~ sch_mono P) ++ nil) (e_fvar_f s) P.
Proof.
  intros s. apply T_Var with (s := sch_mono P);
    [ solve_uniq | apply binds_cons_2; reflexivity | apply inst_mono_self ].
Qed.

Lemma unfold_var_P : forall s,
  typing d_any ((s ~ sch_mono P) ++ nil) (e_unfold (e_fvar_f s)) (typ_Record P_row).
Proof.
  intros s. change (typ_Record P_row) with (open_typ 0 P P_body).
  apply T_Unfold; [ apply P_is_closed | apply P_is_guarded | apply var_P ].
Qed.

(* the receiver's fields reordered with [x] in front: what a spread on [x] reads *)
Lemma P_row_maybe : req P_row (row_Maybe l_x typ_Unit typ_Int P_rest).
Proof.
  unfold P_row, P_rest, l_x, l_moved.
  eapply req_trans; [ apply req_swap; discriminate | ].
  apply req_sym. apply req_pre.
Qed.

Lemma P_row_ext : req (row_Ext l_x typ_Int P_rest) P_row.
Proof.
  unfold P_row, P_rest, l_x, l_moved.
  apply req_sym. apply req_swap. discriminate.
Qed.

Lemma bump_types : forall s, typing d_any ((s ~ sch_mono P) ++ nil) (bump (e_fvar_f s)) P.
Proof.
  intros s. unfold bump. apply T_Fold; [ apply P_is_closed | apply P_is_guarded | ].
  change (open_typ 0 (typ_Mu P_body) P_body) with (open_typ 0 P P_body).
  assert (HU : open_typ 0 P P_body = typ_Record P_row) by reflexivity.
  rewrite HU.
  eapply T_Conv; [ | apply teq_rec; exact P_row_ext ].
  eapply T_Spread with (P := typ_Unit) (T := typ_Int) (R := P_rest).
  - eapply T_Conv; [ apply unfold_var_P | apply teq_rec; exact P_row_maybe ].
  - eapply T_Bin with (A := typ_Int) (B := typ_Int); [ | apply T_Num; [ solve_uniq | exact I ] | apply sig_ring; first [ reflexivity | exact I ] ].
    eapply T_Proj.
    eapply T_Conv; [ apply unfold_var_P | apply teq_rec; apply req_sym; exact P_row_ext ].
Qed.

Lemma ball_record_types : typing d_any nil
  (e_rec (fs_cons l_moved (e_abs (bump (e_fvar_b 0))) (fs_cons l_x (e_num 1) fs_nil)))
  (typ_Record P_row).
Proof.
  apply T_Record; [ | reflexivity | solve_nodup ]. eapply FT_cons.
  - apply T_Abs with (L := {}). intros s Hs.
    cbn [open_exp_wrt_exp open_exp_wrt_exp_rec]. unfold bump.
    exact (bump_types s).
  - eapply FT_cons; [ apply T_Num; [ solve_uniq | exact I ] | apply FT_nil; solve_uniq ].
Qed.

Example ball_types_methods : typing d_any nil ball_methods P.
Proof.
  unfold ball_methods. apply T_Fold; [ apply P_is_closed | apply P_is_guarded | ].
  exact ball_record_types.
Qed.

(* A head coercion does what the checker's equi-recursive equality does
   silently: the record literal has the unrolled type, and one [fold] gives
   it the receiver type.  The erasure of the coerced term is the literal. *)
Example ball_by_head_coercion : typing d_any nil
  (coerce [d_fold] (e_rec (fs_cons l_moved (e_abs (bump (e_fvar_b 0)))
                             (fs_cons l_x (e_num 1) fs_nil)))) P.
Proof.
  eapply coerce_typing.
  - apply (ch_fold P_body); [ apply P_is_closed | apply P_is_guarded | apply ch_nil ].
  - exact ball_record_types.
Qed.

Lemma unfold_ball : typing d_any nil (e_unfold ball_methods) (typ_Record P_row).
Proof.
  change (typ_Record P_row) with (open_typ 0 P P_body).
  apply T_Unfold; [ apply P_is_closed | apply P_is_guarded | exact ball_types_methods ].
Qed.

(* ball_methods.moved() *)
Example ball_moved_types : typing d_any nil ball_moved P.
Proof.
  unfold ball_moved. eapply T_App with (T1 := P).
  - apply T_Proj with (R := row_Ext l_x typ_Int row_Empty). exact unfold_ball.
  - exact ball_types_methods.
Qed.

(* ball_methods.moved().x *)
Example ball_moved_x_types : typing d_any nil ball_moved_x typ_Int.
Proof.
  unfold ball_moved_x.
  eapply T_Conv; [ | apply teq_refl ].
  eapply T_Conv.
  - apply T_Proj with (R := row_Ext l_moved (typ_Arrow P P) row_Empty).
    eapply T_Conv.
    + change (typ_Record P_row) with (open_typ 0 P P_body).
      apply T_Unfold; [ apply P_is_closed | apply P_is_guarded | exact ball_moved_types ].
    + apply teq_rec. apply req_sym. exact P_row_ext.
  - apply teq_refl.
Qed.

(* step = program(p) do p.moved() done *)
Example step_m_types : typing d_any nil step_m (typ_Arrow P P).
Proof.
  unfold step_m. apply T_Abs with (L := {}). intros p Hp.
  cbn [open_exp_wrt_exp open_exp_wrt_exp_rec].
  eapply T_App with (T1 := P).
  - apply T_Proj with (R := row_Ext l_x typ_Int row_Empty). apply unfold_var_P.
  - apply var_P.
Qed.

Example step_ball_types_methods : typing d_any nil (e_app step_m ball_methods) P.
Proof. eapply T_App; [ exact step_m_types | exact ball_types_methods ]. Qed.

(* ---- the source program: erasure removes exactly the folds ---- *)

Example erase_ball : erase ball_methods =
  e_rec (fs_cons l_moved
           (e_abs (e_spread (e_fvar_b 0) l_x (e_bin (e_proj (e_fvar_b 0) l_x) bop_add (e_num 1))))
           (fs_cons l_x (e_num 1) fs_nil)).
Proof. reflexivity. Qed.

Example erase_ball_moved : erase ball_moved =
  e_app (e_proj (erase ball_methods) l_moved) (erase ball_methods).
Proof. reflexivity. Qed.

(* ---- runs ---- *)

Lemma ms_trans : forall a b c, multistep a b -> multistep b c -> multistep a c.
Proof. intros a b c H. induction H; [ auto | intros H2; eapply ms_step; eauto ]. Qed.

Lemma ms_lift : forall (f : exp -> exp) a b,
  (forall x y, step x y -> step (f x) (f y)) -> multistep a b -> multistep (f a) (f b).
Proof. intros f a b Hf H. induction H; [ apply ms_refl | eapply ms_step; eauto ]. Qed.

Lemma ms_proj_methods : forall a b l, multistep a b -> multistep (e_proj a l) (e_proj b l).
Proof. intros. apply ms_lift with (f := fun x => e_proj x l); auto. Qed.

Lemma ms_unfold_methods : forall a b, multistep a b -> multistep (e_unfold a) (e_unfold b).
Proof. intros. apply ms_lift with (f := e_unfold); auto. Qed.

Lemma ms_fold_methods : forall a b, multistep a b -> multistep (e_fold a) (e_fold b).
Proof. intros. apply ms_lift with (f := e_fold); auto. Qed.

Lemma ms_app1_methods : forall a b c, multistep a b -> multistep (e_app a c) (e_app b c).
Proof. intros. apply ms_lift with (f := fun x => e_app x c); auto. Qed.

Lemma ms_spread1_methods : forall a b l c,
  multistep a b -> multistep (e_spread a l c) (e_spread b l c).
Proof. intros. apply ms_lift with (f := fun x => e_spread x l c); auto. Qed.

Lemma ms_spread2_methods : forall v l a b, value v ->
  multistep a b -> multistep (e_spread v l a) (e_spread v l b).
Proof.
  intros v l a b Hv. apply ms_lift with (f := fun x => e_spread v l x).
  intros. apply st_spread2; auto.
Qed.

Lemma ms_bin1_methods : forall a b o c, multistep a b -> multistep (e_bin a o c) (e_bin b o c).
Proof. intros. apply ms_lift with (f := fun x => e_bin x o c); auto. Qed.

(* the fields of ball_methods, and after one [moved] *)
Definition ball_body : exp := bump (e_fvar_b 0).

Definition ball_fields (n : BinNums.Z) : fields :=
  fs_cons l_moved (e_abs ball_body) (fs_cons l_x (e_num n) fs_nil).

Arguments ball_fields n%_znum_scope.

Lemma ball_fields_value : forall n, rec_value (ball_fields n).
Proof. intros n. repeat constructor. Qed.

Lemma ball_value : value ball_methods.
Proof. unfold ball_methods. constructor. constructor. apply ball_fields_value. Qed.

Lemma unfold_ball_runs : multistep (e_unfold ball_methods) (e_rec (ball_fields 1)).
Proof.
  eapply ms_step; [ apply st_unfold_fold; constructor; apply ball_fields_value | apply ms_refl ].
Qed.

(* (unfold ball_methods).moved, the method *)
Lemma moved_field_runs : multistep (e_proj (e_unfold ball_methods) l_moved) (e_abs ball_body).
Proof.
  eapply ms_trans; [ apply ms_proj_methods, unfold_ball_runs | ].
  eapply ms_step; [ apply st_projrec; [ apply ball_fields_value | reflexivity ] | apply ms_refl ].
Qed.

Definition ball2 : exp := e_fold (e_rec (ball_fields 2)).

(* bump(ball_methods): the spread replaces x, the result is folded *)
Lemma bump_ball_runs : multistep (bump ball_methods) ball2.
Proof.
  unfold bump, ball2. apply ms_fold_methods.
  eapply ms_trans; [ apply ms_spread1_methods, unfold_ball_runs | ].
  eapply ms_trans.
  { apply ms_spread2_methods; [ constructor; apply ball_fields_value | ].
    eapply ms_trans; [ apply ms_bin1_methods, ms_proj_methods, unfold_ball_runs | ].
    eapply ms_trans; [ apply ms_bin1_methods; eapply ms_step;
      [ apply st_projrec; [ apply ball_fields_value | reflexivity ] | apply ms_refl ] | ].
    eapply ms_step.
    { apply st_bin; [ constructor | constructor | apply bs_ring_int; reflexivity ]. }
    apply ms_refl. }
  eapply ms_step.
  { apply st_spread; [ apply ball_fields_value | constructor ]. }
  apply ms_refl.
Qed.

(* ball_methods.moved() is ball_methods with x = 2. *)
Example ball_moved_runs : multistep ball_moved ball2.
Proof.
  unfold ball_moved.
  eapply ms_trans; [ apply ms_app1_methods, moved_field_runs | ].
  eapply ms_step; [ apply st_beta, ball_value | ].
  cbn [open_exp_wrt_exp open_exp_wrt_exp_rec]. unfold ball_body, bump.
  exact bump_ball_runs.
Qed.

(* ball_methods.moved().x is 2 *)
Example ball_moved_x_runs : multistep ball_moved_x (e_num 2).
Proof.
  unfold ball_moved_x.
  eapply ms_trans; [ apply ms_proj_methods, ms_unfold_methods, ball_moved_runs | ].
  unfold ball2.
  eapply ms_step; [ apply st_proj, st_unfold_fold; constructor; apply ball_fields_value | ].
  eapply ms_step; [ apply st_projrec; [ apply ball_fields_value | reflexivity ] | apply ms_refl ].
Qed.

(* The source program does the same: its erasure reaches the erased result.
   This is [erase_multistep] on the elaborated run. *)
Example erased_ball_moved_x_runs :
  multistep (erase ball_moved_x) (erase (e_num 2)).
Proof. apply erase_multistep. exact ball_moved_x_runs. Qed.

(* step(ball_methods) is ball_methods.moved() *)
Example step_ball_runs_methods : multistep (e_app step_m ball_methods) ball2.
Proof.
  unfold step_m.
  eapply ms_step; [ apply st_beta, ball_value | ].
  cbn [open_exp_wrt_exp open_exp_wrt_exp_rec].
  exact ball_moved_runs.
Qed.

(* ---- what has no derivation ---- *)

(* The record view of a receiver needs the unfold: a [fold]ed value has the
   mu type, which is no record, so the field read [ball_methods.moved] without it has
   no derivation.  The checker supplies the unfold; elaboration writes it. *)
Example ball_is_not_its_unrolling : forall G, ~ typing d_any G ball_methods (typ_Record P_row).
Proof.
  intros G H. unfold ball_methods in H. destruct (fold_inv _ _ _ _ H) as [B [Hteq _]].
  apply teq_Mu_inv in Hteq. destruct Hteq as [B' [E _]]. discriminate E.
Qed.

Example proj_without_unfold_rejected : forall G T, ~ typing d_any G (e_proj ball_methods l_moved) T.
Proof.
  intros G T H. destruct (proj_inv _ _ _ _ _ H) as [T0 [R [Hb _]]].
  unfold ball_methods in Hb. destruct (fold_inv _ _ _ _ Hb) as [B [Hteq _]].
  apply teq_Mu_inv in Hteq. destruct Hteq as [B' [E _]]. discriminate E.
Qed.

(* ================================================================== *)
(* The shared receiver (ADR 0034 decision 2): T_Obj                    *)
(* ================================================================== *)

(* A method literal's methods all take the receiver

     S Rt = mu t. {moved: (t) -> t; x: Int | Rt}

   [Rt] is the row variable the checker keeps open ([rho] in ADR 0034): a use
   of the literal picks it.  The literal's own type is the closed record. *)

Definition S_body (Rt : row) : typ :=
  typ_Record (row_Ext l_moved (typ_Arrow (typ_Bvar 0) (typ_Bvar 0)) (row_Ext l_x typ_Int Rt)).

Definition S (Rt : row) : typ := typ_Mu (S_body Rt).

Definition S_row (Rt : row) : row :=
  row_Ext l_moved (typ_Arrow (S Rt) (S Rt)) (row_Ext l_x typ_Int Rt).

(* the literal's own record type: the fields and no tail *)
Definition ball_row (Rt : row) : row :=
  row_Ext l_moved (typ_Arrow (S Rt) (S Rt)) (row_Ext l_x typ_Int row_Empty).

(* ball_methods, with its method marked *)
Definition ball_lit : exp :=
  e_rec (fs_meth l_moved (e_abs (bump (e_fvar_b 0))) (fs_cons l_x (e_num 1) fs_nil)).

Section SharedReceiver.

  Variable Rt : row.
  Hypothesis S_unrolls : open_typ 0 (S Rt) (S_body Rt) = typ_Record (S_row Rt).
  Hypothesis S_closed : lct 0 (S Rt).
  Hypothesis S_guarded : guarded (S_body Rt).

  Lemma var_S : forall s, typing d_any ((s ~ sch_mono (S Rt)) ++ nil) (e_fvar_f s) (S Rt).
  Proof.
    intros s. apply T_Var with (s := sch_mono (S Rt));
      [ solve_uniq | apply binds_cons_2; reflexivity | apply inst_mono_self ].
  Qed.

  Lemma unfold_var_S : forall s,
    typing d_any ((s ~ sch_mono (S Rt)) ++ nil) (e_unfold (e_fvar_f s)) (typ_Record (S_row Rt)).
  Proof.
    intros s. rewrite <- S_unrolls. apply T_Unfold; [ exact S_closed | exact S_guarded | apply var_S ].
  Qed.

  Lemma S_row_maybe : req (S_row Rt)
    (row_Maybe l_x typ_Unit typ_Int (row_Ext l_moved (typ_Arrow (S Rt) (S Rt)) Rt)).
  Proof.
    unfold S_row, l_x, l_moved.
    eapply req_trans; [ apply req_swap; discriminate | ].
    apply req_sym. apply req_pre.
  Qed.

  Lemma S_row_ext : req (row_Ext l_x typ_Int (row_Ext l_moved (typ_Arrow (S Rt) (S Rt)) Rt))
                        (S_row Rt).
  Proof.
    unfold S_row, l_x, l_moved. apply req_sym. apply req_swap. discriminate.
  Qed.

  Lemma bump_types_S : forall s,
    typing d_any ((s ~ sch_mono (S Rt)) ++ nil) (bump (e_fvar_f s)) (S Rt).
  Proof.
    intros s. unfold bump. unfold S. apply T_Fold; [ exact S_closed | exact S_guarded | ].
    change (open_typ 0 (typ_Mu (S_body Rt)) (S_body Rt)) with (open_typ 0 (S Rt) (S_body Rt)).
    rewrite S_unrolls.
    eapply T_Conv; [ | apply teq_rec; exact S_row_ext ].
    eapply T_Spread with (P := typ_Unit) (T := typ_Int)
      (R := row_Ext l_moved (typ_Arrow (S Rt) (S Rt)) Rt).
    - eapply T_Conv; [ apply unfold_var_S | apply teq_rec; exact S_row_maybe ].
    - eapply T_Bin with (A := typ_Int) (B := typ_Int);
        [ | apply T_Num; [ solve_uniq | exact I ] | apply sig_ring; first [ reflexivity | exact I ] ].
      eapply T_Proj.
      eapply T_Conv; [ apply unfold_var_S | apply teq_rec; apply req_sym; exact S_row_ext ].
  Qed.

  (* The method takes the receiver once unrolled: S is one unrolling from
     the record the literal builds with [Rt] for its tail. *)
  Lemma obj_shared : meths_shared (row_tail_with (ball_row Rt) Rt)
    (fs_meth l_moved (e_abs (bump (e_fvar_b 0))) (fs_cons l_x (e_num 1) fs_nil)) (ball_row Rt).
  Proof.
    unfold ball_row. cbn [row_tail_with].
    eapply MS_meth with (n := 1) (Rr := S Rt).
    - apply UE_arrow; [ | apply unroll_refl ].
      change (typ_Record (row_Ext l_moved (typ_Arrow (S Rt) (S Rt)) (row_Ext l_x typ_Int Rt)))
        with (typ_Record (S_row Rt)).
      rewrite <- S_unrolls. apply (UE_unfold 0).
    - apply MS_cons. apply MS_nil.
  Qed.

  (* The literal, at any tail the receiver allows. *)
  Theorem ball_lit_types : typing d_any nil ball_lit (typ_Record (ball_row Rt)).
  Proof.
    unfold ball_lit. apply T_Obj with (Rt := Rt).
    - eapply FT_meth.
      + apply T_Abs with (L := {}). intros s Hs.
        cbn [open_exp_wrt_exp open_exp_wrt_exp_rec]. unfold bump.
        exact (bump_types_S s).
      + eapply FT_cons; [ apply T_Num; [ solve_uniq | exact I ] | apply FT_nil; solve_uniq ].
    - exact obj_shared.
    - solve_nodup.
  Qed.

End SharedReceiver.

(* ---- ball_methods: no extension ---- *)

Lemma S_empty_unrolls : open_typ 0 (S row_Empty) (S_body row_Empty) = typ_Record (S_row row_Empty).
Proof. reflexivity. Qed.

Lemma S_empty_closed : lct 0 (S row_Empty).
Proof. simpl. repeat split; first [ exact I | lia ]. Qed.

Lemma S_empty_guarded : guarded (S_body row_Empty).
Proof. unfold guarded. simpl. repeat split; auto. Qed.

Example ball_obj_types : typing d_any nil ball_lit (typ_Record (ball_row row_Empty)).
Proof. exact (ball_lit_types row_Empty S_empty_unrolls S_empty_closed S_empty_guarded). Qed.

(* ---- big = {...ball_methods, size: 10}: the receiver's row takes a use's field ---- *)

Definition l_size : label := 2.
Definition size_row : row := row_Ext l_size typ_Int row_Empty.

Lemma S_size_unrolls : open_typ 0 (S size_row) (S_body size_row) = typ_Record (S_row size_row).
Proof. reflexivity. Qed.

Lemma S_size_closed : lct 0 (S size_row).
Proof. simpl. repeat split; first [ exact I | lia ]. Qed.

Lemma S_size_guarded : guarded (S_body size_row).
Proof. unfold guarded. simpl. repeat split; auto. Qed.

(* The same literal with the row variable set to the one field [size].  The
   literal's record type is the closed one; only the receiver changes. *)
Example ball_size_types : typing d_any nil ball_lit (typ_Record (ball_row size_row)).
Proof. exact (ball_lit_types size_row S_size_unrolls S_size_closed S_size_guarded). Qed.

Definition big : exp := e_spread ball_lit l_size (e_num 10).

Example big_types : typing d_any nil big
  (typ_Record (row_Ext l_size typ_Int (ball_row size_row))).
Proof.
  unfold big.
  eapply T_Spread with (P := typ_Bool) (T := typ_Int) (R := ball_row size_row).
  - eapply T_Conv; [ exact ball_size_types | ].
    apply teq_rec. apply req_sym. apply req_abs. reflexivity.
  - apply T_Num; [ solve_uniq | exact I ].
Qed.

(* big has the receiver's unrolling with its fields in another order, so one
   [fold] makes it the receiver. *)
Lemma big_row_is_receiver :
  req (row_Ext l_size typ_Int (ball_row size_row)) (S_row size_row).
Proof.
  unfold ball_row, S_row, size_row, l_size, l_moved, l_x.
  eapply req_trans; [ apply req_swap; discriminate | ].
  apply req_head; [ apply teq_refl | ].
  apply req_swap. discriminate.
Qed.

Example big_is_receiver : typing d_any nil (e_fold big) (S size_row).
Proof.
  unfold S. apply T_Fold; [ exact S_size_closed | exact S_size_guarded | ].
  change (open_typ 0 (typ_Mu (S_body size_row)) (S_body size_row))
    with (open_typ 0 (S size_row) (S_body size_row)).
  rewrite S_size_unrolls.
  eapply T_Conv; [ exact big_types | apply teq_rec; exact big_row_is_receiver ].
Qed.

(* big.moved() *)
Example big_moved_types : typing d_any nil
  (e_app (e_proj big l_moved) (e_fold big)) (S size_row).
Proof.
  eapply T_App with (T1 := S size_row).
  - eapply T_Proj with (R := row_Ext l_size typ_Int (row_Ext l_x typ_Int row_Empty)).
    eapply T_Conv; [ exact big_types | ].
    apply teq_rec. unfold ball_row, l_size, l_moved, l_x.
    apply req_swap. discriminate.
  - exact big_is_receiver.
Qed.

(* ---- three methods share one receiver ---- *)

Definition l_a : label := 0.
Definition l_b : label := 1.
Definition l_c : label := 2.
Definition l_n : label := 3.

(* mu t. {a: (t) -> t; b: (t) -> t; c: (t) -> t; n: Int} *)
Definition M_body : typ :=
  typ_Record (row_Ext l_a (typ_Arrow (typ_Bvar 0) (typ_Bvar 0))
               (row_Ext l_b (typ_Arrow (typ_Bvar 0) (typ_Bvar 0))
                 (row_Ext l_c (typ_Arrow (typ_Bvar 0) (typ_Bvar 0))
                   (row_Ext l_n typ_Int row_Empty)))).

Definition M : typ := typ_Mu M_body.

Definition M_row : row :=
  row_Ext l_a (typ_Arrow M M) (row_Ext l_b (typ_Arrow M M)
    (row_Ext l_c (typ_Arrow M M) (row_Ext l_n typ_Int row_Empty))).

(* the three methods hand the receiver back *)
Definition three : exp :=
  e_rec (fs_meth l_a (e_abs (e_fvar_b 0))
           (fs_meth l_b (e_abs (e_fvar_b 0))
             (fs_meth l_c (e_abs (e_fvar_b 0))
               (fs_cons l_n (e_num 0) fs_nil)))).

Lemma M_unrolls : open_typ 0 M M_body = typ_Record M_row.
Proof. reflexivity. Qed.

Lemma M_row_tail : row_tail_with M_row row_Empty = M_row.
Proof. reflexivity. Qed.

Lemma M_unfold : unroll_eq 1 M (typ_Record M_row).
Proof. rewrite <- M_unrolls. apply (UE_unfold 0). Qed.

Example three_types : typing d_any nil three (typ_Record M_row).
Proof.
  unfold three. apply T_Obj with (Rt := row_Empty).
  - assert (Hid : typing d_any nil (e_abs (e_fvar_b 0)) (typ_Arrow M M)).
    { apply T_Abs with (L := {}). intros s Hs. cbn [open_exp_wrt_exp open_exp_wrt_exp_rec].
      apply T_Var with (s := sch_mono M);
        [ solve_uniq | apply binds_cons_2; reflexivity | apply inst_mono_self ]. }
    eapply FT_meth; [ exact Hid | ].
    eapply FT_meth; [ exact Hid | ].
    eapply FT_meth; [ exact Hid | ].
    eapply FT_cons; [ apply T_Num; [ solve_uniq | exact I ] | apply FT_nil; solve_uniq ].
  - rewrite M_row_tail.
    eapply MS_meth with (n := 1) (Rr := M);
      [ apply UE_arrow; [ exact M_unfold | apply unroll_refl ] | ].
    eapply MS_meth with (n := 1) (Rr := M);
      [ apply UE_arrow; [ exact M_unfold | apply unroll_refl ] | ].
    eapply MS_meth with (n := 1) (Rr := M);
      [ apply UE_arrow; [ exact M_unfold | apply unroll_refl ] | ].
    apply MS_cons. apply MS_nil.
  - solve_nodup.
Qed.

(* ---- what the marker means ---- *)

(* A literal with a method field is typed by T_Obj alone, so the methods of a
   literal always share one receiver: a derivation hands back one row [Rt]
   and every method's type is a function of the receiver it determines. *)
Theorem obj_one_receiver : forall D G fs T,
  typing D G (e_rec fs) T -> no_meth fs = false ->
  exists R Rt, field_typing D G fs R /\ meths_shared (row_tail_with R Rt) fs R /\
               teqD D (typ_Record R) T.
Proof.
  intros D G fs T H Hm. destruct (rec_inv_ok _ _ _ _ H) as [R [Hft [[Hn | [Rt Hs]] [_ Hq]]]].
  - rewrite Hn in Hm. discriminate.
  - exists R, Rt. repeat split; assumption.
Qed.

(* ---- the shared receiver rejects a method that needs a field the use lacks ---- *)

(* In goat source, with a = 0, b = 1, x = 4 and y = 5:

     lit = {a: program(self) do self.x done, b: program(self) do self.y done}
     {...lit, x: 1}.a()

   Both methods take the one receiver (ADR 0034 decision 2).  [b] reads [y],
   so the receiver has a [y] field, so [a] asks for a receiver with [y]; but
   [{...lit, x: 1}] has the fields [a], [b] and [x] and no [y].  Elaborated,
   every [self.f] is [(unfold self).f] and the call passes the receiver
   folded.  No derivation exists, whatever middle types an [unroll_eq] goes
   through: Calculus/UnrollInv.v reads a receiver's fields off a method's type. *)

Definition l_sx : label := 4.
Definition l_sy : label := 5.

Definition sr_lit : exp :=
  e_rec (fs_meth l_a (e_abs (e_proj (e_unfold (e_fvar_b 0)) l_sx))
           (fs_meth l_b (e_abs (e_proj (e_unfold (e_fvar_b 0)) l_sy)) fs_nil)).

Definition sr_obj : exp := e_spread sr_lit l_sx (e_num 1).

Definition sr_call : exp := e_app (e_proj sr_obj l_a) (e_fold sr_obj).

Lemma sy_ne_sx : l_sy <> l_sx. Proof. discriminate. Qed.
Lemma sy_ne_a : l_sy <> l_a. Proof. discriminate. Qed.
Lemma sy_ne_b : l_sy <> l_b. Proof. discriminate. Qed.
Lemma a_ne_sx : l_a <> l_sx. Proof. discriminate. Qed.

Lemma pi_ext_ne : forall l l' T R, l <> l' -> pi l (row_Ext l' T R) = pi l R.
Proof. intros l l' T R H. cbn [pi]. apply Nat.eqb_neq in H. rewrite H. reflexivity. Qed.

Lemma pi_maybe_ne : forall l l' P T R, l <> l' -> pi l (row_Maybe l' P T R) = pi l R.
Proof. intros l l' P T R H. cbn [pi]. apply Nat.eqb_neq in H. rewrite H. reflexivity. Qed.

(* A variable bound by a lambda has the lambda's type, up to conversion. *)
Lemma bound_var_inv : forall D G0 G x T1 T,
  typing D G0 (e_fvar_f x) T -> G0 = (x ~ sch_mono T1) ++ G -> teqD D T1 T.
Proof.
  intros D G0 G x T1 T H. remember (e_fvar_f x) as e0 eqn:He. revert G T1.
  induction H; intros G' T1' HG; try discriminate He.
  - inversion He; subst.
    assert (Hb' : binds x (sch_mono T1') ((x ~ sch_mono T1') ++ G')) by (apply binds_cons_2; reflexivity).
    rewrite (binds_unique _ _ _ _ _ H0 Hb' H) in H1.
    rewrite (inst_mono_eq _ _ _ H1). apply teqD_refl.
  - eapply teqD_trans; [ eapply IHtyping; eauto | assumption ].
Qed.

Lemma ft_meth_inv : forall D G l e fs R, field_typing D G (fs_meth l e fs) R ->
  exists T R', R = row_Ext l T R' /\ typing D G e T /\ field_typing D G fs R'.
Proof. intros D G l e fs R H. inversion H; subst. eauto. Qed.

Lemma ft_nil_inv : forall D G R, field_typing D G fs_nil R -> R = row_Empty.
Proof. intros D G R H. inversion H; subst. reflexivity. Qed.

Lemma ms_meth_inv : forall Rs l e fs R, meths_shared Rs (fs_meth l e fs) R ->
  exists T R' n Rr, R = row_Ext l T R' /\
    unroll_eq n T (typ_Arrow (typ_Record Rs) Rr) /\ meths_shared Rs fs R'.
Proof. intros Rs l e fs R H. inversion H; subst. eauto 8. Qed.

(* The method [b] reads [y] off its receiver, so [b]'s type is a function of
   a receiver with a [y] field. *)
Lemma self_reads_y : forall D G T,
  typing D G (e_abs (e_proj (e_unfold (e_fvar_b 0)) l_sy)) T -> OD l_sy T.
Proof.
  intros D G T H. destruct (abs_inv _ _ _ _ H) as (L & T1 & T2 & Hbody & Hq).
  pick fresh x for L. specialize (Hbody x Fr).
  change (open_exp_wrt_exp (e_proj (e_unfold (e_fvar_b 0)) l_sy) (e_fvar_f x))
    with (e_proj (e_unfold (e_fvar_f x)) l_sy) in Hbody.
  destruct (proj_inv _ _ _ _ _ Hbody) as (T0 & R0 & Hu & _).
  destruct (unfold_inv _ _ _ _ Hu) as (B & _ & _ & Hv & Hopen).
  pose proof (bound_var_inv _ _ _ _ _ _ Hv eq_refl) as Hvar.
  apply (obs_OD (obs_teqD _ _ _ Hq) l_sy). rewrite OD_arrow.
  apply (obs_OL (obs_teqD _ _ _ Hvar) l_sy).
  apply (obs_OL (obs_unfold B) l_sy).
  apply (obs_OL (obs_teqD _ _ _ Hopen) l_sy).
  rewrite OL_record. left. reflexivity.
Qed.

(* The literal's [a] method has a type that is a function of a receiver with
   a [y] field, because [b] shares its receiver. *)
Lemma sr_lit_inv : forall D G T, typing D G sr_lit T ->
  exists Ta Tb, teqD D (typ_Record (row_Ext l_a Ta (row_Ext l_b Tb row_Empty))) T /\
    OD l_sy Ta.
Proof.
  intros D G T H. unfold sr_lit in H.
  destruct (rec_inv_ok _ _ _ _ H) as (R & Hft & [Hn | [Rt Hs]] & _ & Hq).
  - discriminate Hn.
  - destruct (ft_meth_inv _ _ _ _ _ _ Hft) as (Ta & R1 & -> & _ & Hft1).
    destruct (ft_meth_inv _ _ _ _ _ _ Hft1) as (Tb & R2 & -> & Htb & Hft2).
    rewrite (ft_nil_inv _ _ _ Hft2) in *.
    destruct (ms_meth_inv _ _ _ _ _ Hs) as (Ta' & R1' & na & Ra & E1 & Hua & Hs1).
    injection E1 as <- <-.
    destruct (ms_meth_inv _ _ _ _ _ Hs1) as (Tb' & R2' & nb & Rb & E2 & Hub & _).
    injection E2 as <- _.
    exists Ta, Tb. split; [ exact Hq | ].
    apply (obs_OD (unroll_eq_obs _ _ _ Hua) l_sy). rewrite OD_arrow.
    pose proof (self_reads_y _ _ _ Htb) as Hy.
    apply (obs_OD (unroll_eq_obs _ _ _ Hub) l_sy) in Hy. rewrite OD_arrow in Hy.
    exact Hy.
Qed.

(* What the spread's type says, whichever of its two rules typed it. *)
Lemma sr_obj_inv : forall D G T, typing D G sr_obj T ->
  exists (T0 : typ) (R' : row) (Ta Tb T1 : typ) (rest : list typ),
    teqD D (typ_Record (row_Ext l_sx T0 R')) T /\ OD l_sy Ta /\ ~ rpres_unroll_inv l_sy R' /\
    pi l_a R' = T1 :: rest /\ teqD D T1 Ta.
Proof.
  intros D G T H. destruct (spread_inv _ _ _ _ _ _ H) as (T0 & R' & _ & Hq & Hs).
  assert (Hl : exists R'' : row, typing D G sr_lit (typ_Record R'') /\
                 (R'' = R' \/ exists P : typ, R'' = row_Maybe l_sx P T0 R')).
  { destruct Hs as [[P Hp] | [Hp _]];
      [ exists (row_Maybe l_sx P T0 R') | exists R' ]; split; try assumption;
      [ right; exists P; reflexivity | left; reflexivity ]. }
  destruct Hl as (R'' & Hl & Hr).
  destruct (sr_lit_inv _ _ _ Hl) as (Ta & Tb & Hlit & Hod).
  pose proof (teqD_sym _ _ _ Hlit) as Hlit'.
  destruct (teqD_Record_pi _ _ _ _ _ Hlit') as (T1 & rest & Hpi & Ht1).
  exists T0, R', Ta, Tb, T1, rest. repeat split; try assumption.
  - intros Hp. assert (Hp'' : rpres_unroll_inv l_sy R'').
    { destruct Hr as [-> | [P ->]]; [ exact Hp | apply or_intror; exact Hp ]. }
    assert (HL : OL l_sy (typ_Record R'')) by (rewrite OL_record; exact Hp'').
    apply (obs_OL (obs_teqD _ _ _ Hlit') l_sy) in HL. rewrite OL_record in HL.
    destruct HL as [E | [E | []]]; [ exact (sy_ne_a E) | exact (sy_ne_b E) ].
  - destruct Hr as [-> | [P ->]]; [ exact Hpi | ].
    rewrite (pi_maybe_ne _ _ _ _ _ a_ne_sx) in Hpi. exact Hpi.
Qed.

(* The method's receiver has a [y] field. *)
Lemma sr_obj_method_reads_y : forall D G T0 R0,
  typing D G sr_obj (typ_Record (row_Ext l_a T0 R0)) -> OD l_sy T0.
Proof.
  intros D G T0 R0 H.
  destruct (sr_obj_inv _ _ _ H) as (T0' & R' & Ta & Tb & T1 & rest & Hq & Hod & _ & Hpi & Ht1).
  destruct (teqD_Record_pi _ _ _ _ _ Hq) as (T2 & rest2 & Hpi2 & Ht2).
  rewrite (pi_ext_ne _ _ _ _ a_ne_sx), Hpi in Hpi2. injection Hpi2 as <- _.
  apply (obs_OD (obs_trans _ _ _ (obs_sym _ _ (obs_teqD _ _ _ Ht1)) (obs_teqD _ _ _ Ht2)) l_sy).
  exact Hod.
Qed.

(* The spread has no [y] field. *)
Lemma sr_obj_lacks_y : forall D G T, typing D G sr_obj T -> ~ OL l_sy T.
Proof.
  intros D G T H HL.
  destruct (sr_obj_inv _ _ _ H) as (T0 & R' & _ & _ & _ & _ & Hq & _ & Hn & _).
  apply (obs_OL (obs_teqD _ _ _ Hq) l_sy) in HL. rewrite OL_record in HL.
  destruct HL as [E | HL]; [ exact (sy_ne_sx E) | exact (Hn HL) ].
Qed.

Theorem shared_receiver_rejected : forall D G, ~ exists T, typing D G sr_call T.
Proof.
  intros D G [T H]. destruct (app_inv _ _ _ _ _ H) as (A & B & H1 & H2 & _).
  destruct (proj_inv _ _ _ _ _ H1) as (T0 & R0 & Hobj & Harr).
  pose proof (sr_obj_method_reads_y _ _ _ _ Hobj) as Hy.
  apply (obs_OD (obs_teqD _ _ _ Harr) l_sy) in Hy. rewrite OD_arrow in Hy.
  destruct (fold_inv _ _ _ _ H2) as (Bf & Hmu & _ & _ & Hobj2).
  apply (sr_obj_lacks_y _ _ _ Hobj2).
  apply (obs_OL (obs_unfold Bf) l_sy).
  apply (obs_OL (obs_teqD _ _ _ Hmu) l_sy).
  exact (Hy).
Qed.
