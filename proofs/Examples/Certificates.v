(* Certificates for [vtyping] (Certificate/VTyping.v), carried to [typing_eq] by
   [vtyping_sound]:

     let id = program(a) do a done in {l0: id(true), l1: id(())}
     {l1: true} with l0 := 1, read at the row [l1; l0]

   The first certificate generalizes the type variable [a], names the atom
   each binder opens at, and instantiates [id] at [Bool] and at [Unit].  The
   second moves a field to the front of its row with an explicit [V_Conv].  The
   third converts a function between two spellings of one recursive type, with
   the assumed pairs [V_Conv] carries. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Literals.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Soundness.Meta.
Require Import Goat.Soundness.Sound.
Require Import Goat.Examples.Operators.
Require Import Goat.Calculus.ConvEq.
Require Import Goat.Calculus.ConvEqCheck.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.TypingEq.
Require Import Goat.Certificate.VTyping.
Require Import Stdlib.Lists.List.
Import ListNotations.

Definition ta : atom := proj1_sig (atom_fresh empty).
Definition xa : atom := proj1_sig (atom_fresh empty).
Definition xi : atom := proj1_sig (atom_fresh empty).

Definition l0 : label := 0.
Definition l1 : label := 1.

(* ---- let-polymorphism ---- *)

Definition id_fn : exp := e_abs (e_fvar_b 0).

Definition id_body : exp :=
  e_rec (fs_cons l0 (e_app (e_fvar_b 0) e_true)
          (fs_cons l1 (e_app (e_fvar_b 0) e_unit) fs_nil)).

Definition id_prog : exp := e_let id_fn id_body.

Definition id_ty : typ := typ_Arrow (typ_Var ta) (typ_Var ta).

Definition id_sch_certificates : scheme := gen (pin_ctx typ_Unit nil) id_ty (sortfn_of nil) (rkfn_of nil).

Definition id_row : row := row_Ext l0 typ_Bool (row_Ext l1 typ_Unit row_Empty).

Lemma vinst_id : forall (T : typ),
  sat d_any k_Any T -> lct 0 T -> vinst d_any id_sch_certificates [(ta, T)] nil.
Proof.
  intros T HT Hl.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - intros p [<- | []]. unfold id_sch_certificates, gen, pin_ctx, id_ty. simpl. unfold ftv_sch, sch_mono. simpl. fsetdec.
  - intros p [].
  - intros a Ha. unfold id_sch_certificates, gen, pin_ctx, id_ty in Ha. simpl in Ha. unfold ftv_sch, sch_mono in Ha. simpl in Ha.
    assert (a = ta) by fsetdec. subst a. unfold tsub_of. simpl.
    destruct (Atom.eq_dec ta ta) as [_|n]; [ exact HT | exfalso; apply n; reflexivity ].
  - intros r Hr. unfold id_sch_certificates, gen, pin_ctx, id_ty in Hr. simpl in Hr. unfold frv_sch, sch_mono in Hr. simpl in Hr. fsetdec.
  - constructor; [ exact Hl | constructor ].
  - constructor.
Qed.

Lemma id_var_at : forall T,
  sat d_any k_Any T -> lct 0 T ->
  vtyping d_any ((xi ~ id_sch_certificates) ++ nil) (e_fvar_f xi) (typ_Arrow T T).
Proof.
  intros T HT Hl.
  assert (Heq : typ_Arrow T T = ap_typ (tsub_of [(ta, T)]) (rsub_of nil) (s_body id_sch_certificates)).
  { unfold id_sch_certificates, gen, id_ty, tsub_of. simpl.
    destruct (Atom.eq_dec ta ta) as [_|n]; [ reflexivity | exfalso; apply n; reflexivity ]. }
  rewrite Heq.
  apply (V_Var d_any ((xi ~ id_sch_certificates) ++ nil) xi id_sch_certificates [(ta, T)] nil).
  - solve_uniq.
  - apply binds_cons_2; reflexivity.
  - apply vinst_id; assumption.
Qed.

Definition id_cert : vtyping d_any nil id_prog (typ_Record id_row).
Proof.
  unfold id_prog. eapply V_Let with (T1 := id_ty) (Tm := typ_Unit) (Vt := {{ta}}) (Vr := {}) (ks := nil) (rks := nil) (x := xi).
  - reflexivity.
  - unfold id_ty, pin_ctx, ftv_sch, sch_mono. simpl. unfold ftv_sch. simpl. fsetdec.
  - unfold pin_ctx, frv_sch, sch_mono. simpl. unfold frv_sch. simpl. fsetdec.
  - intros _ a Ha. unfold sortfn_of. simpl. discriminate.
  - apply V_Abs with (x := xa); [ simpl; fsetdec | ].
    simpl. apply (V_Var _ _ xa (sch_mono (typ_Var ta)) nil nil).
    + solve_uniq.
    + apply binds_cons_2; reflexivity.
    + refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); [ intros p [] | intros p [] | intros a Ha; exfalso; simpl in Ha; fsetdec | intros r Hr; exfalso; simpl in Hr; fsetdec | constructor | constructor ].
  - simpl. fsetdec.
  - unfold id_body, open_exp_wrt_exp. simpl. fold id_sch_certificates.
    apply V_Record; [ | reflexivity | solve_nodup ].
    apply VF_cons_vtyping.
    + eapply V_App; [ apply (id_var_at typ_Bool); [ simpl; auto | exact I ] | apply V_True; solve_uniq ].
    + apply VF_cons_vtyping; [ | apply VF_nil_vtyping; solve_uniq ].
      eapply V_App; [ apply (id_var_at typ_Unit); [ simpl; auto | exact I ] | apply V_Unit; solve_uniq ].
Qed.

Example id_prog_types : typing_eq d_any nil id_prog (typ_Record id_row).
Proof. exact (vtyping_sound _ _ _ _ id_cert). Qed.

(* ---- a record spread, with an explicit conversion ---- *)

Definition spread_prog : exp := e_spread (e_rec (fs_cons l1 e_true fs_nil)) l0 (e_num 1).

Definition row_l1 : row := row_Ext l1 typ_Bool row_Empty.

Definition spread_cert : vtyping d_any nil spread_prog
    (typ_Record (row_Ext l1 typ_Bool (row_Ext l0 typ_Int row_Empty))).
Proof.
  unfold spread_prog.
  eapply V_Conv with (T := typ_Record (row_Ext l0 typ_Int row_l1)) (V := nil).
  - eapply V_SpreadL with (R := row_l1).
    + apply V_Record; [ apply VF_cons_vtyping; [ apply V_True; solve_uniq | apply VF_nil_vtyping; solve_uniq ] | reflexivity | solve_nodup ].
    + reflexivity.
    + apply V_Num; [ solve_uniq | exact I ].
  - intros a b [].
  - left. apply teq_teqD. apply teq_rec. apply req_swap. unfold l0, l1. discriminate.
Qed.

Example spread_prog_types : typing_eq d_any nil spread_prog
    (typ_Record (row_Ext l1 typ_Bool (row_Ext l0 typ_Int row_Empty))).
Proof. exact (vtyping_sound _ _ _ _ spread_cert). Qed.

(* ---- a conversion between two spellings of a recursive type ---- *)

(* [mu a. a -> a] unrolled once, and unrolled twice. *)
Definition self_ty : typ := typ_Mu (typ_Arrow (typ_Bvar 0) (typ_Bvar 0)).

Definition once_ty : typ := typ_Arrow self_ty self_ty.

Definition twice_ty : typ := typ_Arrow self_ty once_ty.

Definition self_pairs : list (typ * typ) :=
  [ (typ_Arrow once_ty once_ty, typ_Arrow once_ty twice_ty);
    (once_ty, twice_ty);
    (self_ty, once_ty) ].

Lemma self_pairs_checked : checked d_any self_pairs.
Proof.
  assert (Ho : hnf once_ty once_ty) by (apply hnf_here; exact I).
  assert (Hs : hnf self_ty once_ty) by (apply hnf_mu, hnf_here; exact I).
  intros a b [E | [E | [E | []]]]; inversion E; subst a b.
  - exists (typ_Arrow once_ty once_ty), (typ_Arrow once_ty twice_ty).
    split; [ apply hnf_here; exact I | split; [ apply hnf_here; exact I | ] ].
    apply hm_arrow; [ left; apply teqD_refl | right; right; left; reflexivity ].
  - exists once_ty, twice_ty.
    split; [ exact Ho | split; [ apply hnf_here; exact I | ] ].
    apply hm_arrow; [ left; apply teqD_refl | right; right; right; left; reflexivity ].
  - exists once_ty, once_ty.
    split; [ exact Hs | split; [ exact Ho | ] ].
    apply hm_arrow; left; apply teqD_refl.
Qed.

Definition self_cert :
  vtyping d_any nil (e_abs (e_fvar_b 0)) (typ_Arrow once_ty twice_ty).
Proof.
  apply V_Conv with (T := typ_Arrow once_ty once_ty) (V := self_pairs).
  - apply V_Abs with (x := xa); [ simpl; fsetdec | ].
    apply (V_Var _ _ xa (sch_mono once_ty) nil nil).
    + solve_uniq.
    + apply binds_cons_2; reflexivity.
    + refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); [ intros p [] | intros p [] | intros a Ha; exfalso; simpl in Ha; fsetdec | intros r Hr; exfalso; simpl in Hr; fsetdec | constructor | constructor ].
  - exact self_pairs_checked.
  - right. left. reflexivity.
Qed.

Example self_prog_types : typing_eq d_any nil (e_abs (e_fvar_b 0)) (typ_Arrow once_ty twice_ty).
Proof. exact (vtyping_sound _ _ _ _ self_cert). Qed.

(* No assumed pairs make a [mu] with no head equal to [Int]. *)
Example headless_is_not_int : forall V, checked d_any V -> ~ agree d_any V (typ_Mu (typ_Bvar 0)) typ_Int.
Proof.
  intros V Hc Ha. exact (geq_mu_var_not_int d_any (checked_sound d_any V Hc _ _ Ha)).
Qed.
