(* Inference in the context of a program's foreign names (phase 6b).  The
   differential test types a program that declares `foreign` functions by
   running the algorithm in a context with one monomorphic entry for each: the
   `k`th declared function is the variable [oa k], at its signature.  A
   program is closed once those names are in the context. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Defs.
Require Import Goat.Inference.Infer.
Require Import Goat.Inference.Held.Held.
Require Import Goat.Inference.Substitutions.
Require Import Goat.Inference.ElaboratingW.

Fixpoint host_env_from (k : nat) (Ts : list typ) : ctx :=
  match Ts with
  | nil => nil
  | T :: rest => (oa k ~ sch_mono T) ++ host_env_from (S k) rest
  end.

Definition host_env (Ts : list typ) : ctx := host_env_from 0 Ts.

Definition infer_closed_host (fuel : nat) (Ts : list typ) (e : exp) : option (denv * typ) :=
  match infer fuel d_any (host_env Ts) e 0 with
  | None => None
  | Some (_, D, T, n, _, H) =>
      match dis_top fuel D H n with
      | None => None
      | Some (d, D', _) => Some (D', apT d T)
      end
  end.

(* With no foreign names it is the closed algorithm. *)
Lemma infer_closed_host_nil : forall fuel e,
  infer_closed_host fuel nil e = infer_closed_env fuel e.
Proof.
  intros fuel e. unfold infer_closed_host, infer_closed_env, infer_closed_elab, host_env.
  simpl. destruct (infer fuel d_any nil e 0) as [[[[[[s D] T] n] e'] H]|]; [ | reflexivity ].
  destruct (dis_top fuel D H n) as [[[d D'] n']|]; reflexivity.
Qed.
