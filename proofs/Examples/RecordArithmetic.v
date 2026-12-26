(* Record arithmetic (ADR 0012): worked examples.

   In goat source, with the labels x = 0, y = 1 and p = 2:

     {x: 1} + {x: 2}                           = {x: 3}
     {p: {x: 2, y: 3}, x: 4} * {x: 5, p: {y: 7, x: 11}}
                                               = {p: {x: 22, y: 21}, x: 20}
     {x: 1, y: true} + {x: 2, y: false}        has no derivation
     r / r, r : {x: Float | rest}              has a derivation when rest is
                                               [Quot] and none when it is only
                                               [Numeric]

   The second sum lists its fields in another order at both levels, and each
   field finds its partner by label.  The accepted examples fail to compile if
   a rule is dropped; the rejected one fails if a record that holds a
   non-number becomes [Numeric].  The differential test runs the inference
   algorithm on record sums (differential/README.md); evaluating it here
   exceeds any reasonable time. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Literals.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Presence.
Require Import Goat.Calculus.RecordArithmetic.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Examples.Operators.
Require Import Goat.Soundness.Sound.
Require Import Goat.Calculus.Types.
Require Import Goat.Calculus.SatTeq.
Require Import Goat.Calculus.Subst.
Require Import Stdlib.Lists.List.
Import ListNotations.

Definition lx : label := 0.
Definition ly : label := 1.
Definition lp_record_arithmetic : label := 2.

Definition xrec (n : exp) : exp := e_rec (fs_cons lx n fs_nil).

(* ---- {x: 1} + {x: 2} ---- *)

Definition row_x : row := row_Ext lx typ_Int row_Empty.

Example xrec_types : forall n, typing d_any nil (xrec (e_num n)) (typ_Record row_x).
Proof.
  intros n. unfold xrec, row_x. apply T_Record; [ | reflexivity | solve_nodup ]. eapply FT_cons;
    [ apply T_Num; [ solve_uniq | exact I ] | apply FT_nil; solve_uniq ].
Qed.

Example record_sum_types :
  typing d_any nil (e_bin (xrec (e_num 1)) bop_add (xrec (e_num 2))) (typ_Record row_x).
Proof.
  eapply T_Bin with (A := typ_Record row_x) (B := typ_Record row_x);
    [ apply xrec_types | apply xrec_types | apply sig_ring ].
  - reflexivity.
  - simpl. split; exact I.
Qed.

Example record_sum_runs :
  multistep (e_bin (xrec (e_num 1)) bop_add (xrec (e_num 2))) (xrec (e_num 3)).
Proof.
  unfold xrec.
  eapply ms_step.
  { apply st_binrec; [ (intro Hx; discriminate Hx) | repeat constructor | repeat constructor | ].
    eapply rz_cons; [ reflexivity | apply rz_nil ]. }
  eapply ms_step.
  { apply st_rec, stf_here. apply st_bin; [ constructor | constructor | ].
    exact (bs_ring_int bop_add 1 2 eq_refl eq_refl). }
  apply ms_refl.
Qed.

(* ---- nested records, in another order ---- *)

Definition row_inner : row := row_Ext lx typ_Int (row_Ext ly typ_Int row_Empty).
Definition row_outer : row := row_Ext lp_record_arithmetic (typ_Record row_inner) (row_Ext lx typ_Int row_Empty).

Definition inner_l : exp := e_rec (fs_cons lx (e_num 2) (fs_cons ly (e_num 3) fs_nil)).
Definition inner_r : exp := e_rec (fs_cons ly (e_num 7) (fs_cons lx (e_num 11) fs_nil)).
Definition outer_l : exp := e_rec (fs_cons lp_record_arithmetic inner_l (fs_cons lx (e_num 4) fs_nil)).
Definition outer_r : exp := e_rec (fs_cons lx (e_num 5) (fs_cons lp_record_arithmetic inner_r fs_nil)).

Example inner_l_types : typing d_any nil inner_l (typ_Record row_inner).
Proof.
  unfold inner_l, row_inner. apply T_Record; [ | reflexivity | solve_nodup ]. eapply FT_cons;
    [ apply T_Num; [ solve_uniq | exact I ] | ].
  eapply FT_cons; [ apply T_Num; [ solve_uniq | exact I ] | apply FT_nil; solve_uniq ].
Qed.

Example inner_r_types : typing d_any nil inner_r (typ_Record row_inner).
Proof.
  unfold inner_r, row_inner.
  eapply T_Conv with (T := typ_Record (row_Ext ly typ_Int (row_Ext lx typ_Int row_Empty))).
  - apply T_Record; [ | reflexivity | solve_nodup ]. eapply FT_cons; [ apply T_Num; [ solve_uniq | exact I ] | ].
    eapply FT_cons; [ apply T_Num; [ solve_uniq | exact I ] | apply FT_nil; solve_uniq ].
  - apply teq_rec. apply req_swap. unfold lx, ly. discriminate.
Qed.

Example outer_l_types : typing d_any nil outer_l (typ_Record row_outer).
Proof.
  unfold outer_l, row_outer. apply T_Record; [ | reflexivity | solve_nodup ]. eapply FT_cons; [ exact inner_l_types | ].
  eapply FT_cons; [ apply T_Num; [ solve_uniq | exact I ] | apply FT_nil; solve_uniq ].
Qed.

Example outer_r_types : typing d_any nil outer_r (typ_Record row_outer).
Proof.
  unfold outer_r, row_outer.
  eapply T_Conv with (T := typ_Record (row_Ext lx typ_Int
                             (row_Ext lp_record_arithmetic (typ_Record row_inner) row_Empty))).
  - apply T_Record; [ | reflexivity | solve_nodup ]. eapply FT_cons; [ apply T_Num; [ solve_uniq | exact I ] | ].
    eapply FT_cons; [ exact inner_r_types | apply FT_nil; solve_uniq ].
  - apply teq_rec. apply req_swap. unfold lx, lp_record_arithmetic. discriminate.
Qed.

Example nested_product_types :
  typing d_any nil (e_bin outer_l bop_mul outer_r) (typ_Record row_outer).
Proof.
  eapply T_Bin with (A := typ_Record row_outer) (B := typ_Record row_outer);
    [ apply outer_l_types | apply outer_r_types | apply sig_ring ].
  - reflexivity.
  - simpl. repeat split; exact I.
Qed.

Example nested_product_runs :
  multistep (e_bin outer_l bop_mul outer_r)
    (e_rec (fs_cons lp_record_arithmetic (e_rec (fs_cons lx (e_num 22) (fs_cons ly (e_num 21) fs_nil)))
              (fs_cons lx (e_num 20) fs_nil))).
Proof.
  unfold outer_l, outer_r, inner_l, inner_r.
  eapply ms_step.
  { apply st_binrec; [ (intro Hx; discriminate Hx) | repeat constructor | repeat constructor | ].
    eapply rz_cons; [ reflexivity | ].
    eapply rz_cons; [ reflexivity | apply rz_nil ]. }
  eapply ms_step.
  { apply st_rec, stf_here. apply st_binrec; [ (intro Hx; discriminate Hx) | repeat constructor | repeat constructor | ].
    eapply rz_cons; [ reflexivity | ].
    eapply rz_cons; [ reflexivity | apply rz_nil ]. }
  eapply ms_step.
  { apply st_rec, stf_here, st_rec, stf_here. apply st_bin; [ constructor | constructor | ].
    exact (bs_ring_int bop_mul 2 11 eq_refl eq_refl). }
  eapply ms_step.
  { apply st_rec, stf_here, st_rec, stf_cons; [ constructor | ].
    apply stf_here. apply st_bin; [ constructor | constructor | ].
    exact (bs_ring_int bop_mul 3 7 eq_refl eq_refl). }
  eapply ms_step.
  { apply st_rec, stf_cons; [ repeat constructor | ].
    apply stf_here. apply st_bin; [ constructor | constructor | ].
    exact (bs_ring_int bop_mul 4 5 eq_refl eq_refl). }
  apply ms_refl.
Qed.

(* ---- what has no derivation ---- *)

(* A field that is not a number: {y: true} is not [Numeric], so the sum of two
   such records has no type, whatever the other fields are. *)
Definition mixed_l : exp := e_rec (fs_cons lx (e_num 1) (fs_cons ly e_true fs_nil)).
Definition mixed_r : exp := e_rec (fs_cons lx (e_num 2) (fs_cons ly e_false fs_nil)).

Example mixed_record_sum_rejected : forall T,
  ~ typing d_any nil (e_bin mixed_l bop_add mixed_r) T.
Proof.
  intros T H. unfold mixed_l, mixed_r in H.
  destruct (bin_inv _ _ _ _ _ _ H) as [A [B [R [H1 [H2 [Hs _]]]]]].
  destruct (rec_inv _ _ _ _ H1) as [Rf [Hft Hq]].
  destruct (teqD_Record_inv _ _ _ Hq) as [R2 [-> Hr]].
  destruct (bin_sig_record _ bop_add _ _ _ (ltac:(intro Hx; discriminate Hx)) Hs) as [-> [-> Hrow]].
  inversion Hft; subst.
  match goal with Hf : field_typing _ _ (fs_cons ly e_true fs_nil) _ |- _ => inversion Hf; subst end.
  match goal with Ht : typing _ _ e_true _ |- _ => apply true_inv in Ht end.
  match goal with Hf : field_typing _ _ fs_nil _ |- _ => inversion Hf; subst end.
  cbn [nfR] in Hr.
  destruct (rm_req _ _ Hr ly (nfT d_any T1) (row_Ext lx (nfT d_any T0) row_Empty)
              (rm_ext_skip ly lx (nfT d_any T0) (row_Ext ly (nfT d_any T1) row_Empty) (nfT d_any T1) row_Empty
                 ltac:(unfold lx, ly; discriminate) (rm_ext_here ly (nfT d_any T1) row_Empty)))
    as [T' [R' [Hrm [Hteq _]]]].
  destruct (rm_row_sig _ _ _ _ _ _ (row_sig_nf _ _ _ Hrow) Hrm) as [Hb _].
  match goal with Ht : teqD d_any typ_Bool ?T1 |- _ =>
    assert (Hbt : teq typ_Bool T') by (eapply teq_trans; [ exact Ht | exact Hteq ]) end.
  apply teq_Bool_inv in Hbt. subst T'.
  sig_absurd Hb.
Qed.

(* ---- a quotient of records with fields the row does not name ---- *)

(* The rest of the row is a row variable.  [/] needs it [Quot]: a [Numeric]
   rest may be filled with an [Int] field, which [/] does not take. *)
Definition row_open (rest : rowvar) : row := row_Ext lx typ_Float (row_Var rest).

Definition rest_of (k : sort) : denv :=
  DEnv (fun _ => k_Any) (fun _ => RK k (fun l => Nat.eqb l lx)).

Definition self_quotient (x : atom) : exp := e_bin (e_fvar_f x) bop_div (e_fvar_f x).

Example open_record_quotient_types : forall x rest,
  typing (rest_of k_Quot) (x ~ sch_mono (typ_Record (row_open rest))) (self_quotient x)
    (typ_Record (row_open rest)).
Proof.
  intros x rest.
  assert (Hx : typing (rest_of k_Quot) (x ~ sch_mono (typ_Record (row_open rest))) (e_fvar_f x)
                 (typ_Record (row_open rest))).
  { apply T_Var with (s := sch_mono (typ_Record (row_open rest)));
      [ solve_uniq | apply binds_one_3; reflexivity | apply inst_mono_self ]. }
  eapply T_Bin; [ exact Hx | exact Hx | apply sig_quot ].
  simpl. split; [ exact I | apply finer_refl ].
Qed.

Example open_record_quotient_rejected : forall x rest T,
  ~ typing (rest_of k_Numeric) (x ~ sch_mono (typ_Record (row_open rest))) (self_quotient x) T.
Proof.
  intros x rest T H. unfold self_quotient in H.
  destruct (bin_inv _ _ _ _ _ _ H) as [A [B [R [H1 [_ [Hs _]]]]]].
  destruct (var_inv _ _ _ _ H1) as [s [Tv [Hb [Hi Ht]]]].
  apply binds_one_iff in Hb as [_ ->].
  apply inst_mono_eq in Hi. subst Tv.
  inversion Hs; subst; try (simpl in *; discriminate).
  destruct (teqD_Record_inv _ _ _ Ht) as [R' [-> Hr]].
  match goal with Hq : sat _ k_Quot _ |- _ => cbn [sat] in Hq; apply rsat_nf in Hq; rename Hq into Hquot end.
  apply (rsat_req _ _ _ _ (req_sym _ _ Hr)) in Hquot.
  apply rsat_nf in Hquot. destruct Hquot as [_ Hrest]. simpl in Hrest.
  inversion Hrest; subst; congruence.
Qed.
