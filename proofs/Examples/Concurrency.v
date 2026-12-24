(* Concurrency, worked (ADR 0048).  `channel`, `bounded_channel` and `spawn`
   are host names with polymorphic schemes (`host_poly`, Calculus/Values.v,
   and the instances of HostCalls.v), and the handle they return is a record of
   functions that each take the handle first: `talk.send(3)` is the dot call
   `(unfold talk).send talk 3`.

   The scheme quantifies the handle's own type `h` apart from the message type
   `a`, because each function ignores the handle it is passed.  The checker's
   handle is the recursive type that instantiates `h`, and it is its own
   unrolling: instantiating `h` with `mu t. {send: t -> Int -> Unit; ...}` gives
   a record whose function types mention that same `mu` (`channel_instance`).
   So `fold` of the host's answer is the handle, `unfold` of the handle is what
   the call reads a function off, and the handle itself is the first argument.

   Each program below is typed in a context that holds only the host name, and
   each is safe whatever the host does at the name (`talk_send_is_safe`,
   `job_receive_is_safe`): a reachable state is a value, steps, or the host's
   trap.  A handle's message type is fixed by the instance chosen for `a`, so a
   second message of another type is a second instance of `a`, which the
   checker's value restriction never allows for one channel. *)

From Stdlib Require Import List.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Literals.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Calculus.Subst.
Require Import Goat.Soundness.Meta.
Require Import Goat.Soundness.Sound.
Require Import Goat.Examples.HostCalls.
Require Import Goat.Examples.Results.
From Stdlib Require Import Lia.

(* ---- the handle's type ---- *)

(* The channel handle at message type `A`, with the handle's own type as index
   0: `send` is label 0, `receive` 1 and `try_receive` 2. *)
Definition channel_body (A : typ) : typ :=
  typ_Record (row_Ext 0 (typ_Arrow (typ_Bvar 0) (typ_Arrow A typ_Unit))
    (row_Ext 1 (typ_Arrow (typ_Bvar 0) A)
      (row_Ext 2 (typ_Arrow (typ_Bvar 0)
                    (typ_Grp option_group_host_calls (typ_Arrow A typ_Unit)))
        row_Empty))).

Definition IntChannel : typ := typ_Mu (channel_body typ_Int).

Example IntChannel_is_closed : lct 0 IntChannel.
Proof. simpl. repeat split; first [ exact I | lia ]. Qed.

Example IntChannel_is_guarded : guarded (channel_body typ_Int).
Proof. unfold guarded. simpl. repeat split; auto. Qed.

(* The task handle, labels 1 and 2: `receive` gives `Result(A, String)` and
   `try_receive` an `Option` of it. *)
Definition task_body (A : typ) : typ :=
  typ_Record (row_Ext 1 (typ_Arrow (typ_Bvar 0) (result_ty A typ_String))
    (row_Ext 2 (typ_Arrow (typ_Bvar 0)
                  (typ_Grp option_group_host_calls
                     (typ_Arrow (result_ty A typ_String) typ_Unit)))
      row_Empty)).

Definition IntTask : typ := typ_Mu (task_body typ_Int).

Example IntTask_is_closed : lct 0 IntTask.
Proof. simpl. repeat split; first [ exact I | lia ]. Qed.

Example IntTask_is_guarded : guarded (task_body typ_Int).
Proof. unfold guarded. simpl. repeat split; auto. Qed.

(* ---- the host's schemes, at the handle ---- *)

Definition at_int_and (a h : atom) (handle : typ) : tsub :=
  fun x : atom => if x == a then typ_Int else if x == h then handle else typ_Var x.

Lemma at_int_and_a : forall a h handle, at_int_and a h handle a = typ_Int.
Proof.
  intros. unfold at_int_and. cbv beta.
  destruct (a == a); [ reflexivity | contradiction ].
Qed.

Lemma at_int_and_h : forall a h handle, a <> h -> at_int_and a h handle h = handle.
Proof.
  intros a h handle Hne. unfold at_int_and. cbv beta.
  destruct (h == a) as [E | _]; [ symmetry in E; contradiction | ].
  destruct (h == h); [ reflexivity | contradiction ].
Qed.

Lemma at_int_and_closed : forall a h handle,
  lct 0 handle -> forall x : atom, lct 0 (at_int_and a h handle x).
Proof.
  intros a h handle Hc x. unfold at_int_and. cbv beta.
  destruct (x == a); [ exact I | ]. destruct (x == h); [ exact Hc | exact I ].
Qed.

Lemma at_int_and_identity : forall a h handle (x : atom),
  x `notin` ({{a}} `union` {{h}}) -> at_int_and a h handle x = typ_Var x.
Proof.
  intros a h handle x Hx. unfold at_int_and. cbv beta.
  destruct (x == a); [ subst; fsetdec | ]. destruct (x == h); [ subst; fsetdec | reflexivity ].
Qed.

Lemma at_int_and_any : forall a h handle,
  sat d_any k_Any handle -> forall x : atom, sat d_any k_Any (at_int_and a h handle x).
Proof.
  intros a h handle Hs x. unfold at_int_and. cbv beta.
  destruct (x == a); [ exact I | ]. destruct (x == h); [ exact Hs | ].
  cbn. apply finer_refl.
Qed.

(* The checker's handle is the instance `h := handle` of the scheme, and the
   instance of the scheme's record is the handle's own unrolling. *)
Example channel_instance : forall a h, a <> h ->
  inst d_any (typ_Arrow typ_Unit (open_typ 0 IntChannel (channel_body typ_Int)))
    (channel_scheme a h).
Proof.
  intros a h Hne.
  exists (at_int_and a h IntChannel), idr.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - intros x Hx. apply at_int_and_identity. exact Hx.
  - intros r Hr. reflexivity.
  - unfold channel_scheme, poly_scheme, channel_handle, send_ty, receive_ty,
      try_receive_ty, channel_body, IntChannel. cbn.
    rewrite at_int_and_a, at_int_and_h by exact Hne. reflexivity.
  - intros x Hx. apply at_int_and_any. exact I.
  - intros r Hr. cbn in Hr. fsetdec.
  - split; [ apply at_int_and_closed; exact IntChannel_is_closed | intros r; exact I ].
Qed.

Definition spawn_scheme (a h : atom) : scheme :=
  poly_scheme a h
    (typ_Arrow (typ_Arrow typ_Unit (typ_Var a))
       (task_handle 1 2 option_group_host_calls result_g a h)).

Definition spawn_ctx (x a h : atom) : ctx := [(x, spawn_scheme a h)].

Lemma spawn_scheme_is_host_poly : forall a h, a <> h -> host_poly (spawn_scheme a h).
Proof.
  intros a h Hne. apply hp_spawn; [ exact Hne | discriminate | reflexivity | reflexivity ].
Qed.

Lemma spawn_host_ctx : forall x a h, a <> h -> host_ctx (spawn_ctx x a h).
Proof.
  intros x a h Hne y s Hb. destruct Hb as [E | []]. inversion E; subst.
  right. apply spawn_scheme_is_host_poly. exact Hne.
Qed.

Example spawn_instance : forall a h, a <> h ->
  inst d_any (typ_Arrow (typ_Arrow typ_Unit typ_Int) (open_typ 0 IntTask (task_body typ_Int)))
    (spawn_scheme a h).
Proof.
  intros a h Hne.
  exists (at_int_and a h IntTask), idr.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - intros x Hx. apply at_int_and_identity. exact Hx.
  - intros r Hr. reflexivity.
  - unfold spawn_scheme, poly_scheme, task_handle, task_receive_ty,
      task_try_receive_ty, outcome_ty, task_body, IntTask. cbn.
    rewrite at_int_and_a, at_int_and_h by exact Hne. reflexivity.
  - intros x Hx. apply at_int_and_any. exact I.
  - intros r Hr. cbn in Hr. fsetdec.
  - split; [ apply at_int_and_closed; exact IntTask_is_closed | intros r; exact I ].
Qed.

(* ---- programs ---- *)

(* `talk = channel(); talk.send(3)`:
   `(fun talk => (unfold talk).send talk 3) (fold (channel ()))`. *)
Definition talk_send (ch : atom) : exp :=
  e_app
    (e_abs (e_app (e_app (e_proj (e_unfold (e_fvar_b 0)) 0) (e_fvar_b 0)) (e_num 3)))
    (e_fold (e_app (e_fvar_f ch) e_unit)).

Example talk_send_types : forall ch a h, a <> h ->
  typing d_any (channel_ctx ch a h) (talk_send ch) typ_Unit.
Proof.
  intros ch a h Hne.
  assert (Hu : uniq (channel_ctx ch a h)) by solve_uniq.
  eapply T_App.
  - apply T_Abs with (L := {{ch}}). intros t Ht.
    cbn [open_exp_wrt_exp open_exp_wrt_exp_rec].
    assert (Hu2 : uniq ((t ~ sch_mono IntChannel) ++ channel_ctx ch a h)) by solve_uniq.
    assert (Ht_ty : typing d_any ((t ~ sch_mono IntChannel) ++ channel_ctx ch a h)
                      (e_fvar_f t) IntChannel)
      by (apply T_Var with (s := sch_mono IntChannel);
          [ exact Hu2 | apply binds_cons_2; reflexivity | apply inst_mono_self ]).
    assert (Hun : typing d_any ((t ~ sch_mono IntChannel) ++ channel_ctx ch a h)
                    (e_unfold (e_fvar_f t))
                    (typ_Record (row_Ext 0 (typ_Arrow IntChannel (typ_Arrow typ_Int typ_Unit))
                       (row_Ext 1 (typ_Arrow IntChannel typ_Int)
                          (row_Ext 2 (typ_Arrow IntChannel
                             (typ_Grp option_group_host_calls (typ_Arrow typ_Int typ_Unit)))
                             row_Empty)))))
      by (change (typ_Record _) with (open_typ 0 IntChannel (channel_body typ_Int));
          apply T_Unfold; [ apply IntChannel_is_closed | apply IntChannel_is_guarded | exact Ht_ty ]).
    eapply T_App; [ eapply T_App; [ eapply T_Proj; exact Hun | exact Ht_ty ] | ].
    apply T_Num; [ exact Hu2 | exact I ].
  - apply T_Fold; [ apply IntChannel_is_closed | apply IntChannel_is_guarded | ].
    eapply T_App.
    + apply T_Var with (s := channel_scheme a h);
        [ exact Hu | left; reflexivity | apply channel_instance; exact Hne ].
    + apply T_Unit. exact Hu.
Qed.

(* Whatever the host answers at `channel`, the program is never stuck. *)
Corollary talk_send_is_safe : forall ch a h e', a <> h ->
  @hmultistep (channel_ctx ch a h) (talk_send ch) e' ->
  value e' \/ (exists e'', @hstep (channel_ctx ch a h) e' e'')
    \/ (exists k, @htraps (channel_ctx ch a h) e' k).
Proof.
  intros ch a h e' Hne Hms.
  eapply soundness_host; [ apply channel_host_ctx; exact Hne | | exact Hms ].
  apply talk_send_types. exact Hne.
Qed.

(* `job = spawn(program() do 42 done); job.receive()`:
   `(fun job => (unfold job).receive job) (fold (spawn (fun _ => 42)))`. *)
Definition job_receive (sp : atom) : exp :=
  e_app
    (e_abs (e_app (e_proj (e_unfold (e_fvar_b 0)) 1) (e_fvar_b 0)))
    (e_fold (e_app (e_fvar_f sp) (e_abs (e_num 42)))).

Example job_receive_types : forall sp a h, a <> h ->
  typing d_any (spawn_ctx sp a h) (job_receive sp) (result_ty typ_Int typ_String).
Proof.
  intros sp a h Hne.
  assert (Hu : uniq (spawn_ctx sp a h)) by solve_uniq.
  eapply T_App.
  - apply T_Abs with (L := {{sp}}). intros t Ht.
    cbn [open_exp_wrt_exp open_exp_wrt_exp_rec].
    assert (Hu2 : uniq ((t ~ sch_mono IntTask) ++ spawn_ctx sp a h)) by solve_uniq.
    assert (Ht_ty : typing d_any ((t ~ sch_mono IntTask) ++ spawn_ctx sp a h)
                      (e_fvar_f t) IntTask)
      by (apply T_Var with (s := sch_mono IntTask);
          [ exact Hu2 | apply binds_cons_2; reflexivity | apply inst_mono_self ]).
    assert (Hun : typing d_any ((t ~ sch_mono IntTask) ++ spawn_ctx sp a h)
                    (e_unfold (e_fvar_f t))
                    (typ_Record (row_Ext 1
                       (typ_Arrow IntTask (result_ty typ_Int typ_String))
                       (row_Ext 2 (typ_Arrow IntTask
                          (typ_Grp option_group_host_calls
                             (typ_Arrow (result_ty typ_Int typ_String) typ_Unit)))
                          row_Empty))))
      by (change (typ_Record _) with (open_typ 0 IntTask (task_body typ_Int));
          apply T_Unfold; [ apply IntTask_is_closed | apply IntTask_is_guarded | exact Ht_ty ]).
    eapply T_App; [ eapply T_Proj; exact Hun | exact Ht_ty ].
  - apply T_Fold; [ apply IntTask_is_closed | apply IntTask_is_guarded | ].
    eapply T_App.
    + apply T_Var with (s := spawn_scheme a h);
        [ exact Hu | left; reflexivity | apply spawn_instance; exact Hne ].
    + apply T_Abs with (L := {{sp}}). intros u Hu'.
      cbn [open_exp_wrt_exp open_exp_wrt_exp_rec].
      apply T_Num; [ solve_uniq | exact I ].
Qed.

Corollary job_receive_is_safe : forall sp a h e', a <> h ->
  @hmultistep (spawn_ctx sp a h) (job_receive sp) e' ->
  value e' \/ (exists e'', @hstep (spawn_ctx sp a h) e' e'')
    \/ (exists k, @htraps (spawn_ctx sp a h) e' k).
Proof.
  intros sp a h e' Hne Hms.
  eapply soundness_host; [ apply spawn_host_ctx; exact Hne | | exact Hms ].
  apply job_receive_types. exact Hne.
Qed.
