(* Multi-step reduction and stuck terms. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Types.
Require Import Goat.Calculus.Values.
Require Import Goat.Calculus.Step.
Require Import Goat.Calculus.Typing.

Lemma marks_step_fields : forall G0 fs fs', @hstep_fields G0 fs fs' -> marks fs' = marks fs.
Proof. intros G0 fs fs' H. induction H; simpl; try rewrite IHhstep_fields; reflexivity. Qed.

(* Reflexive-transitive closure, for the soundness corollary. *)
Inductive hmultistep {G : ctx} : exp -> exp -> Prop :=
 | ms_refl : forall e, @hmultistep G e e
 | ms_step : forall e1 e2 e3, @hstep G e1 e2 -> @hmultistep G e2 e3 -> @hmultistep G e1 e3.

Notation multistep := (@hmultistep nil).

(* A term is stuck if it is not a value, cannot step, and raises no error
   (section 7). *)
Definition stuck (e : exp) : Prop :=
  ~ value e /\ (forall e', ~ step e e') /\ (forall k, ~ traps e k).
