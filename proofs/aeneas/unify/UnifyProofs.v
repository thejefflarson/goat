From Stdlib Require Import ZArith Lia.
From Metalib Require Import Metatheory.
Require Import Primitives.
Import Primitives.Primitives.
Require Import Unify.
Import Unify.Unify.

Lemma node_is_index_usize : forall s id,
  store_node s id =
    (i <- scalar_cast U32 Usize id; alloc_vec_Vec_index_usize s.(store_nodes) i).
Proof.
  intros s id. unfold store_node.
  destruct (scalar_cast U32 Usize id) as [i|e]; [|reflexivity].
  assert (z : Node_t) by exact Node_PresYes.
  exact (alloc_vec_Vec_index_eq s.(store_nodes) i z).
Qed.

Lemma unify_ty_out_of_fuel : forall n s a b,
  store_unify_ty (S n) s a b 0%u32 =
    Ok (Core_result_Result_Err UnifyError_OutOfFuel, s).
Proof. reflexivity. Qed.

Lemma unify_ok_or_err : forall n s a b,
  (exists e, store_unify n s a b = Fail_ e) \/
  (exists r s', store_unify n s a b = Ok (r, s')).
Proof.
  intros n s a b.
  destruct (store_unify n s a b) as [[r s']|e].
  - right. eauto.
  - left. eauto.
Qed.

Print Assumptions node_is_index_usize.
Print Assumptions unify_ty_out_of_fuel.
Print Assumptions unify_ok_or_err.
Print Assumptions store_unify.
