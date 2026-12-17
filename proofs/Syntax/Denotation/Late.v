(* A group of function declarations that stays where it is written (Syntax/Denotation/Denotation.v,
   [DK_late] and [DK_group_late]): the group mentions a name bound earlier in
   the block, so it is not hoisted, and the block reads as a nested group.
   One function must name itself, or [fn_place] would read it as a plain
   binding; several must form one run (every cut crossed by a mention), or the
   run would split into several nested groups. *)

From Stdlib Require Import String List Arith Lia Bool.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Syntax.Denotation.Denotation.
Require Import Goat.Syntax.Denotation.Runs.
Open Scope string_scope.
Open Scope list_scope.

Section Late.

  Context {TT : TagTable}.
  Variable var_of : string -> termvar.
  Variable tbl : list string.

  Lemma late_group : forall ds xs vs, Den_fdecls var_of tbl ds xs vs -> ds <> [] ->
    run_linked (List.map var_of xs) vs ->
    (length xs = 1 -> existsb (mentions_any (List.map var_of xs)) vs = true) ->
    forall ctx, existsb (mentions_any ctx) vs = true ->
    forall rest, fn_run_names var_of rest = [] ->
    forall b, (forall fin, Den_blk var_of tbl (List.map var_of xs ++ ctx) fin rest [] [] b) ->
    forall fin,
      Den_blk var_of tbl ctx fin (ds ++ rest) [] [] (wrap_group (List.map var_of xs) vs b).
  Proof.
    intros ds xs vs Hden Hne Hlink Hself ctx Hctx rest Hrest b Hb fin.
    destruct (fdecls_single_or_group var_of tbl ds xs vs Hden Hne)
      as [(d & x & v & -> & -> & -> & Hd & Hfn) | Hmany].
    - cbn [List.map] in *.
      specialize (Hself eq_refl). simpl in Hself, Hctx.
      rewrite orb_false_r in Hself, Hctx.
      assert (Hrun : mentions_any (fn_run_names var_of rest) v = false)
        by (rewrite Hrest; reflexivity).
      assert (Hplace : fn_place (var_of x) v b = wrap_group [var_of x] [v] b).
      { unfold fn_place. unfold mentions_any in Hself. simpl in Hself.
        rewrite orb_false_r in Hself. rewrite Hself. reflexivity. }
      cbn [app]. rewrite <- Hplace.
      eapply DK_late; [ exact Hd | exact Hfn | exact Hctx | exact Hrun | exact (Hb _) ].
    - assert (Hrun : existsb (mentions_any (fn_run_names var_of rest)) vs = false)
        by (rewrite Hrest; apply mentions_none).
      eapply DK_group_late with (ys := []) (gs := []);
        [ exact Hden | exact Hmany | exact Hlink | exact Hrun | exact Hctx | exact (Hb _) ].
  Qed.

End Late.
