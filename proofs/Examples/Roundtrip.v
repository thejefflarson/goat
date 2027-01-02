(* The hypotheses of T3 are satisfiable, and the labels one is not vacuous. *)

From Stdlib Require Import String List Lia.
Import ListNotations.
Require Import Goat.Goat_ott.
Require Import Goat.Syntax.Grammar.
Require Import Goat.Syntax.Peg.Peg.
Require Import Goat.Syntax.Parse.
Require Import Goat.Syntax.Printer.Printer.
Require Import Goat.Syntax.Roundtrip.Roundtrip.
Open Scope string_scope.
Open Scope list_scope.

(* The core without tags: the empty table. *)
Lemma roundtrip_plain : forall var_of e,
  names_distinct var_of -> tags_in [] e -> scoped [] 0 e -> Interned e ->
  exists t, peg (E_rule R_goat) (print [] e) (Ok [t] []) /\ (forall kinds, Den_goat_with var_of [] [] kinds t e).
Proof.
  intros var_of e Hd Ht Hs Hi.
  destruct (print_parse_roundtrip var_of [] e Hd (conj (Forall_nil _) (NoDup_nil _)) Ht
              (or_introl eq_refl) Hs Hi) as (t & H1 & H2 & _).
  exists t. split; assumption.
Qed.

(* x = 1; {lab0: x}.lab0 *)
Definition sample : exp :=
  e_let (e_num 1) (e_proj (e_rec (fs_cons 0 (e_fvar_b 0) fs_nil)) 0).

Example sample_scoped : scoped [] 0 sample.
Proof. simpl. repeat split; first [ lia | exact I | reflexivity | (right; exact I) ]. Qed.

Example sample_interned : Interned sample.
Proof.
  intros n Hn. simpl in Hn. destruct Hn as [<- | [<- | []]]; vm_compute; reflexivity.
Qed.

Example sample_roundtrip : forall var_of,
  names_distinct var_of ->
  exists t, peg (E_rule R_goat) (print [] sample) (Ok [t] []) /\ (forall kinds, Den_goat_with var_of [] [] kinds t sample).
Proof.
  intros var_of Hdistinct.
  exact (roundtrip_plain var_of sample Hdistinct ltac:(simpl; tauto) sample_scoped sample_interned).
Qed.

(* A record whose first label is lab1 is numbered 0 when read back. *)
Example not_interned : ~ Interned (e_rec (fs_cons 1 e_true fs_nil)).
Proof.
  intros H. assert (Hin : List.In 1 (lbls [] 0 (e_rec (fs_cons 1 e_true fs_nil)))) by (left; reflexivity).
  specialize (H 1 Hin). vm_compute in H. discriminate H.
Qed.

(* x = "s"; if 1 < 2 then x else "t" done + ... : a string, a conditional and
   operations, nested one inside another through parentheses. *)
Definition sample_operations : exp :=
  e_let (e_str [])
    (e_ite (e_bin (e_num 1) bop_lt (e_bin (e_num 2) bop_add (e_num 3)))
           (e_fvar_b 0)
           (e_str [])).

Example sample_operations_scoped : scoped [] 0 sample_operations.
Proof. simpl. repeat split; first [ lia | exact I | reflexivity | (right; exact I) ]. Qed.

Example sample_operations_interned : Interned sample_operations.
Proof. intros n Hn. simpl in Hn. destruct Hn. Qed.

Example sample_operations_roundtrip : forall var_of,
  names_distinct var_of ->
  exists t, peg (E_rule R_goat) (print [] sample_operations) (Ok [t] []) /\
            (forall kinds, Den_goat_with var_of [] [] kinds t sample_operations).
Proof.
  intros var_of Hdistinct.
  exact (roundtrip_plain var_of sample_operations Hdistinct ltac:(simpl; tauto)
           sample_operations_scoped sample_operations_interned).
Qed.

(* x = 1.5; if true then x done: a Float literal, and a conditional whose
   missing else the parser reads as the unit value. *)
Definition sample_float_noelse : exp :=
  e_let (e_dec 5) (e_ite e_true (e_fvar_b 0) e_unit).

Example sample_float_noelse_scoped : scoped [] 0 sample_float_noelse.
Proof. simpl. repeat split; first [ exact I | lia | reflexivity | (left; reflexivity) ]. Qed.

Example sample_float_noelse_interned : Interned sample_float_noelse.
Proof. intros n Hn. simpl in Hn. destruct Hn. Qed.

Example sample_float_noelse_roundtrip : forall var_of,
  names_distinct var_of ->
  exists t, peg (E_rule R_goat) (print [] sample_float_noelse) (Ok [t] []) /\
            (forall kinds, Den_goat_with var_of [] [] kinds t sample_float_noelse).
Proof.
  intros var_of Hdistinct.
  exact (roundtrip_plain var_of sample_float_noelse Hdistinct ltac:(simpl; tauto)
           sample_float_noelse_scoped sample_float_noelse_interned).
Qed.

(* The unit value has no literal in the grammar, so it is not printable on its
   own; it is printed as an empty function body and as a call with no
   arguments. *)
Example unit_is_not_printed : ~ scoped [] 0 e_unit.
Proof. intros H. exact H. Qed.

(* x = (program(y) do done); x(): the empty function body and a call with no
   arguments. *)
Definition sample_unit : exp :=
  e_let (e_abs e_unit) (e_app (e_fvar_b 0) e_unit).

Example sample_unit_scoped : scoped [] 0 sample_unit.
Proof. simpl. repeat split; first [ exact I | lia | reflexivity | (left; reflexivity) ]. Qed.

Example sample_unit_interned : Interned sample_unit.
Proof. intros n Hn. simpl in Hn. destruct Hn. Qed.

Example sample_unit_roundtrip : forall var_of,
  names_distinct var_of ->
  exists t, peg (E_rule R_goat) (print [] sample_unit) (Ok [t] []) /\
            (forall kinds, Den_goat_with var_of [] [] kinds t sample_unit).
Proof.
  intros var_of Hdistinct.
  exact (roundtrip_plain var_of sample_unit Hdistinct ltac:(simpl; tauto)
           sample_unit_scoped sample_unit_interned).
Qed.

(* Two mutually recursive functions, then a call of the first:
   g0_0 = program(v1) do g0_1(v1) done; g0_1 = program(v1) do g0_0(v1) done; g0_0(1).
   The group is first in its block, so its members are the block's hoisted
   functions, and a member's name stands for the projection of that member from
   the group's binder. *)
Definition sample_group : exp :=
  e_letrec
    (fs_cons 0 (e_abs (e_app (e_proj (e_fvar_b 1) 1) (e_fvar_b 0)))
       (fs_cons 1 (e_abs (e_app (e_proj (e_fvar_b 1) 0) (e_fvar_b 0))) fs_nil))
    (e_app (e_proj (e_fvar_b 0) 0) (e_num 1)).

Example sample_group_printed :
  print [] sample_group =
    [TName "g0_0"; TSym "="; TSym "program"; TSym "("; TName "v1"; TSym ")"; TSym "do";
     TName "g0_1"; TSym "("; TName "v1"; TSym ")"; TSym "done"; TSym ";";
     TName "g0_1"; TSym "="; TSym "program"; TSym "("; TName "v1"; TSym ")"; TSym "do";
     TName "g0_0"; TSym "("; TName "v1"; TSym ")"; TSym "done"; TSym ";";
     TName "g0_0"; TSym "("; TNum 1; TSym ")"].
Proof. reflexivity. Qed.

Example sample_group_scoped : scoped [] 0 sample_group.
Proof.
  simpl. repeat (first [ exact I | reflexivity | lia | split
    | (intros m Hm; injection Hm as <-; lia) | right ]).
Qed.

Example sample_group_interned : Interned sample_group.
Proof. intros n Hn. simpl in Hn. destruct Hn. Qed.

Example sample_group_roundtrip : forall var_of,
  names_distinct var_of ->
  exists t, peg (E_rule R_goat) (print [] sample_group) (Ok [t] []) /\
            (forall kinds, Den_goat_with var_of [] [] kinds t sample_group).
Proof.
  intros var_of Hdistinct.
  exact (roundtrip_plain var_of sample_group Hdistinct ltac:(simpl; tauto)
           sample_group_scoped sample_group_interned).
Qed.

(* x = 1; f = program(n) do x + f(n) done; f(2). The function uses the binding
   before it, so its group opens after the binding when read back. *)
Definition sample_late : exp :=
  e_let (e_num 1)
    (e_letrec
       (fs_cons 0 (e_abs (e_bin (e_fvar_b 2) bop_add (e_app (e_proj (e_fvar_b 1) 0) (e_fvar_b 0))))
          fs_nil)
       (e_app (e_proj (e_fvar_b 0) 0) (e_num 2))).

Example sample_late_printed :
  print [] sample_late =
    [TName "v0"; TSym "="; TNum 1; TSym ";";
     TName "g1_0"; TSym "="; TSym "program"; TSym "("; TName "v2"; TSym ")"; TSym "do";
     TName "v0"; TSym "+"; TName "g1_0"; TSym "("; TName "v2"; TSym ")"; TSym "done"; TSym ";";
     TName "g1_0"; TSym "("; TNum 2; TSym ")"].
Proof. reflexivity. Qed.

Example sample_late_scoped : scoped [] 0 sample_late.
Proof.
  simpl. repeat (first [ exact I | reflexivity | lia | split
    | (intros m Hm; injection Hm as <-; lia) | right ]).
  - eexists. split; [ left; reflexivity | cbn; left; reflexivity ].
  - intros j H1 H2. cbn in H2. lia.
  - intros _. eexists. split; [ reflexivity | cbn; right; left; split; reflexivity ].
Qed.

Example sample_late_interned : Interned sample_late.
Proof. intros n Hn. simpl in Hn. destruct Hn. Qed.

Example sample_late_roundtrip : forall var_of,
  names_distinct var_of ->
  exists t, peg (E_rule R_goat) (print [] sample_late) (Ok [t] []) /\
            (forall kinds, Den_goat_with var_of [] [] kinds t sample_late).
Proof.
  intros var_of Hdistinct.
  exact (roundtrip_plain var_of sample_late Hdistinct ltac:(simpl; tauto)
           sample_late_scoped sample_late_interned).
Qed.

(* x = 1; {...(x), lab0: x}: a spread, printed with a parenthesised base. *)
Definition sample_spread : exp :=
  e_let (e_num 1) (e_spread (e_fvar_b 0) 0 (e_fvar_b 0)).

Example sample_spread_scoped : scoped [] 0 sample_spread.
Proof. simpl. repeat split; first [ exact I | lia | reflexivity ]. Qed.

Example sample_spread_interned : Interned sample_spread.
Proof.
  intros n Hn. simpl in Hn. destruct Hn as [<- | []]; vm_compute; reflexivity.
Qed.

Example sample_spread_roundtrip : forall var_of,
  names_distinct var_of ->
  exists t, peg (E_rule R_goat) (print [] sample_spread) (Ok [t] []) /\
            (forall kinds, Den_goat_with var_of [] [] kinds t sample_spread).
Proof.
  intros var_of Hdistinct.
  exact (roundtrip_plain var_of sample_spread Hdistinct ltac:(simpl; tauto)
           sample_spread_scoped sample_spread_interned).
Qed.

(* A restrict is written only inside a rest pattern, which also binds the
   labels it removes, so the printer has no text for a bare restrict. *)
Example restrict_is_not_printed : ~ scoped [] 0 (e_restrict e_true 0).
Proof. intros H. exact H. Qed.
