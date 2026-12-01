From Stdlib Require Import ZArith Lia.
From Metalib Require Import Metatheory.
Require Import Primitives.
Import Primitives.Primitives.
Require Import Toy.
Import Toy.Toy.

Lemma arena_read_is_index_usize : forall a i,
  arena_read a i = alloc_vec_Vec_index_usize (arena_slots a) i.
Proof.
  intros a i. unfold arena_read.
  assert (z : u32) by (exists 0%Z; vm_compute; split; discriminate).
  exact (alloc_vec_Vec_index_eq (arena_slots a) i z).
Qed.

Print Assumptions arena_read_is_index_usize.
Print Assumptions arena_find.
