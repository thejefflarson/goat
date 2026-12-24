(* Phase 3 of ADR 0037: worked examples for tag groups, construction and
   `match` (docs/archive/closed-tags-plan.md, docs/archive/phase3-proof-plan.md).

   A group is declared by its name, as bytes, and the slots of each of its tags
   (Calculus/Defs.v), so two groups of one shape are two types: code 0 is
   the group itself, 1 to 5 are Int, Float, Bool, Unit, String, and 6 + j is
   the group's implicit parameter j (a `_`).  So, in goat source:

     tag Shot  = Miss | Hit(Int)          shot   = ("Shot", [[]; [1]])
     tag Level = Low | Medium | High      level  = ("Level", [[]; []; []])
     tag List  = Empty | Link(_, List)    list_g = ("List", [[]; [6; 0]])

   The accepted examples fail to compile if a rule is dropped.  The rejected
   ones fail if exhaustiveness, or the one type per parameter that makes a
   group generic without mixing, is dropped. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Literals.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.TagGroups.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.Subst.
Require Import Goat.Soundness.Sound.
Require Import Stdlib.Lists.List.
Import ListNotations.
From Stdlib Require Import Lia.

Definition shot : gdecl := ([83; 104; 111; 116], [ []; [1] ]).
Definition level : gdecl := ([76; 101; 118; 101; 108], [ []; []; [] ]).
Definition list_g : gdecl := ([76; 105; 115; 116], [ []; [6; 0] ]).

(* ---- construction ---- *)

(* Hit(3): the payload is the closed record of the tag's slots. *)
Definition hit3 : exp := e_con shot 1 (e_rec (fs_cons 0 (e_num 3) fs_nil)).

Example hit3_types : typing d_any nil hit3 (typ_Grp shot (spine [])).
Proof.
  unfold hit3. apply T_Con; [ simpl; lia | ].
  cbn. apply T_Record; [ | reflexivity | solve_nodup ]. eapply FT_cons;
    [ apply T_Num; [ solve_uniq | exact I ] | apply FT_nil; solve_uniq ].
Qed.

(* A tag with no payload carries Unit. *)
Example miss_types : typing d_any nil (e_con shot 0 e_unit) (typ_Grp shot (spine [])).
Proof. apply T_Con; [ simpl; lia | cbn; apply T_Unit; solve_uniq ]. Qed.

(* The group's parameter is fresh at each construction: Empty is a list of
   anything. *)
Example empty_is_every_list : forall T,
  typing d_any nil (e_con list_g 0 e_unit) (typ_Grp list_g (spine [T])).
Proof. intros T. apply T_Con; [ simpl; lia | cbn; apply T_Unit; solve_uniq ]. Qed.

(* Link(1, Link(2, Empty)), which is the list literal [1, 2]: one parameter
   fixes the element type of the whole value, and the group's own name in the
   second slot carries the same parameter down the spine. *)
Definition empty_l : exp := e_con list_g 0 e_unit.
Definition link (h t : exp) : exp :=
  e_con list_g 1 (e_rec (fs_cons 0 h (fs_cons 1 t fs_nil))).
Definition one_two : exp := link (e_num 1) (link (e_num 2) empty_l).

Lemma link_types : forall h t T,
  typing d_any nil h T -> typing d_any nil t (typ_Grp list_g (spine [T])) ->
  typing d_any nil (link h t) (typ_Grp list_g (spine [T])).
Proof.
  intros h t T Hh Ht. unfold link. apply T_Con; [ simpl; lia | ].
  cbn. apply T_Record; [ | reflexivity | solve_nodup ]. eapply FT_cons; [ exact Hh | ].
  eapply FT_cons; [ exact Ht | apply FT_nil; solve_uniq ].
Qed.

Example one_two_types : typing d_any nil one_two (typ_Grp list_g (spine [typ_Int])).
Proof.
  unfold one_two. apply link_types.
  - apply T_Num; [ solve_uniq | exact I ].
  - apply link_types; [ apply T_Num; [ solve_uniq | exact I ] | apply empty_is_every_list ].
Qed.

(* A tag with one `_` value: tag Boxed = Box(_).  The checker accepts
   `if c then Box(w) else Box(2.5) done` with w a computed Int, and elaboration
   writes float(w) (ADR 0040), so both sides are Boxed of Float.  This covers
   that elaborated term; the rules give no conversion under the constructor, so
   a Box already built from an Int does not become a Box of Float. *)
Definition boxed : gdecl := ([66; 111; 120; 101; 100], [ [6] ]).
Definition box (e : exp) : exp := e_con boxed 0 (e_rec (fs_cons 0 e fs_nil)).

Lemma box_types : forall G e T,
  typing d_any G e T -> typing d_any G (box e) (typ_Grp boxed (spine [T])).
Proof.
  intros G e T He. unfold box. apply T_Con; [ simpl; lia | ].
  cbn. apply T_Record; [ | reflexivity | solve_nodup ].
  eapply FT_cons; [ exact He | apply FT_nil; exact (typing_uniq _ _ _ _ He) ].
Qed.

Example widened_box_types : forall w : termvar,
  typing d_any [(w, sch_mono typ_Int)]
    (e_ite e_true (box (e_tofloat (e_fvar_f w))) (box (e_dec 0)))
    (typ_Grp boxed (spine [typ_Float])).
Proof.
  intros w. apply T_If; [ apply T_True; solve_uniq | | ]; apply box_types.
  - apply T_ToFloat with (A := typ_Int); [ | exact I ].
    eapply T_Var with (s := sch_mono typ_Int);
      [ solve_uniq | left; reflexivity | apply inst_mono_self ].
  - apply T_Dec; solve_uniq.
Qed.

(* ---- match ---- *)

(* match s do Miss then 0 Hit(p) then p.0 done *)
Definition shot_arms : arms :=
  arms_cons 0 (e_num 0) (arms_cons 1 (e_proj (e_fvar_b 0) 0) arms_nil).

Definition read_shot (s : exp) : exp := e_match shot s shot_arms.

Example read_hit3_types : typing d_any nil (read_shot hit3) typ_Int.
Proof.
  unfold read_shot. eapply T_Match with (L := {}) (Ts := []).
  - exact hit3_types.
  - unfold arms_wf. cbn. repeat split.
    + constructor; [ intros [H|H]; [ discriminate | contradiction ] | constructor; [ intros [] | constructor ] ].
    + intros tg [H|[H|[]]]; subst; simpl; lia.
    + right. intros tg Hlt. simpl. destruct tg as [|[|tg]]; [ left | right; left | ]; auto; lia.
  - intros tg body Hf x Hx. unfold shot_arms in Hf. cbn in Hf.
    destruct tg as [|[|tg]]; cbn in Hf.
    + inversion Hf; subst. cbn. apply T_Num; [ solve_uniq | exact I ].
    + inversion Hf; subst. cbn [open_exp_wrt_exp open_exp_wrt_exp_rec tag_payload shot payload_ty slots_row slot_ty nth_error].
      eapply T_Proj. apply T_Var with (s := sch_mono (typ_Record (row_Ext 0 typ_Int row_Empty)));
        [ solve_uniq | apply binds_cons_2; reflexivity | apply inst_mono_self ].
    + discriminate.
  - intros e0 Hd. discriminate.
Qed.

(* It runs: the arm for Hit takes the payload record, and the projection reads
   the Int out of it. *)
Example read_hit3_runs : multistep (read_shot hit3) (e_num 3).
Proof.
  unfold read_shot, hit3, shot_arms.
  eapply ms_step; [ apply st_match_arm; [ repeat constructor | reflexivity ] | ].
  cbn [open_exp_wrt_exp open_exp_wrt_exp_rec open_fields_wrt_exp_rec].
  eapply ms_step; [ apply st_projrec; [ repeat constructor | reflexivity ] | ].
  apply ms_refl.
Qed.

(* An else covers the tags no arm names: Hit(p) then p.0 else 0. *)
Definition shot_else_arms : arms :=
  arms_cons 1 (e_proj (e_fvar_b 0) 0) (arms_else (e_num 0)).

Example else_arm_runs : multistep (e_match shot (e_con shot 0 e_unit) shot_else_arms) (e_num 0).
Proof.
  unfold shot_else_arms.
  eapply ms_step; [ apply st_match_else; [ repeat constructor | reflexivity | reflexivity ] | ].
  apply ms_refl.
Qed.

(* An else on an exhaustive match is accepted too (arms_wf asks for coverage
   only when there is no else). *)
Example else_after_full_cover_is_wf :
  arms_wf shot (arms_cons 0 (e_num 0) (arms_cons 1 (e_num 1) (arms_else (e_num 2)))).
Proof.
  unfold arms_wf. cbn. repeat split.
  - constructor; [ intros [H|[]]; discriminate | constructor; [ intros [] | constructor ] ].
  - intros tg [H|[H|[]]]; subst; simpl; lia.
  - left. discriminate.
Qed.

(* ---- what has no derivation ---- *)

(* A match without an else names every tag of its group: Hit alone does not. *)
Definition partial_arms : arms := arms_cons 1 (e_proj (e_fvar_b 0) 0) arms_nil.

Example partial_match_rejected : forall T,
  ~ typing d_any nil (e_match shot hit3 partial_arms) T.
Proof.
  intros T H. destruct (match_inv _ _ _ _ _ _ H) as [L [Ts [T0 [_ [Hwf _]]]]].
  destruct Hwf as [_ [_ [Hne | Hall]]].
  - apply Hne. reflexivity.
  - assert (Hin : In 0 (arms_idx partial_arms)) by (apply Hall; simpl; lia).
    destruct Hin as [Hin | []]. discriminate Hin.
Qed.

(* A tag twice is rejected as well. *)
Example repeated_arm_rejected : forall T,
  ~ typing d_any nil
      (e_match shot hit3 (arms_cons 0 (e_num 0) (arms_cons 0 (e_num 1) (arms_else (e_num 2))))) T.
Proof.
  intros T H. destruct (match_inv _ _ _ _ _ _ H) as [L [Ts [T0 [_ [Hwf _]]]]].
  destruct Hwf as [Hnd _]. cbn in Hnd. inversion Hnd; subst.
  apply H2. left. reflexivity.
Qed.

(* A tag outside the group does not construct. *)
Example tag_outside_group_rejected : forall T,
  ~ typing d_any nil (e_con shot 2 e_unit) T.
Proof.
  intros T H. destruct (con_inv _ _ _ _ _ _ H) as [Ts [Hlt _]]. simpl in Hlt. lia.
Qed.


(* Groups are nominal: two declarations of one shape are two groups, and
   `if c then Ping else Pong` has no type when Ping and Pong are in different
   ones. *)
Definition group_a : gdecl := ([65], [ [] ]).
Definition group_b : gdecl := ([66], [ [] ]).

Example same_shape_groups_differ : typ_Grp group_a (spine []) <> typ_Grp group_b (spine []).
Proof. discriminate. Qed.

Example ping_or_pong_rejected : forall T,
  ~ typing d_any nil (e_ite e_true (e_con group_a 0 e_unit) (e_con group_b 0 e_unit)) T.
Proof.
  intros T H. destruct (ite_inv _ _ _ _ _ _ H) as [T' [_ [H2 [H3 _]]]].
  destruct (con_inv _ _ _ _ _ _ H2) as [Ts [_ [_ Ha]]].
  destruct (con_inv _ _ _ _ _ _ H3) as [Ts' [_ [_ Hb]]].
  pose proof (teqD_trans _ _ _ _ Ha (teqD_sym _ _ _ Hb)) as Hab.
  apply teqD_Grp_inv in Hab. destruct Hab as [A' [E _]]. injection E as E. discriminate E.
Qed.

(* A group is generic but does not mix: the parameter is one type throughout a
   value.  Link(true, Link("a", Empty)) has no derivation, because the tail
   would have to be a list of Bool and it is a list of String. *)

(* Link(h, t) at a type: the head has the type of the group's parameter, and
   the tail is a list of the same parameter. *)
Lemma link_inv : forall D G h t T, typing D G (link h t) T ->
  exists A B Ts, typing D G h A /\ typing D G t B /\
    teqD D A (nth 0 Ts typ_Unit) /\ teqD D B (typ_Grp list_g (spine Ts)) /\
    teqD D (typ_Grp list_g (spine Ts)) T.
Proof.
  intros D G h t T H. unfold link in H.
  destruct (con_inv _ _ _ _ _ _ H) as [Ts [_ [Hp Hg]]]. cbn in Hp.
  destruct (rec_inv _ _ _ _ Hp) as [R [Hft Hr]].
  apply teqD_Record_inv in Hr. destruct Hr as [R2 [E Hreq]]. injection E as E. subst R2.
  inversion Hft; subst.
  match goal with Hf : field_typing _ _ (fs_cons 1 _ _) _ |- _ => inversion Hf; subst end.
  exists T0, T1, Ts. refine (conj _ (conj _ (conj _ (conj _ Hg)))); try assumption.
  - pose proof (proj2 (req_pres _ _ Hreq) 0) as H0. cbn in H0. inversion H0; subst. assumption.
  - pose proof (proj2 (req_pres _ _ Hreq) 1) as H1. cbn in H1. inversion H1; subst. assumption.
Qed.

Definition mixed : exp := link e_true (link (e_str [97]) empty_l).

Example mixed_list_rejected : forall T, ~ typing d_any nil mixed T.
Proof.
  intros T H. unfold mixed in H.
  destruct (link_inv _ _ _ _ _ H) as [A [B [Ts [Hh [Ht [HA [HB _]]]]]]].
  destruct (link_inv _ _ _ _ _ Ht) as [A' [B' [Ts' [Hh' [_ [HA' [_ Hg']]]]]]].
  pose proof (teqD_trans _ _ _ _ Hg' HB) as Hsp.
  apply teqD_Grp_inv in Hsp. destruct Hsp as [Z [E Hz]]. injection E as E. subst Z.
  pose proof (teqD_nth _ _ _ (teqD_spine_inv _ _ _ Hz) 0) as Hn.
  apply true_inv in Hh. apply str_inv in Hh'.
  assert (Hbs : teqD d_any typ_Bool typ_String).
  { eapply teqD_trans; [ exact Hh | ]. eapply teqD_trans; [ exact HA | ].
    eapply teqD_trans; [ apply teqD_sym; exact Hn | ].
    eapply teqD_trans; [ apply teqD_sym; exact HA' | ]. apply teqD_sym. exact Hh'. }
  apply teqD_Bool_inv in Hbs. discriminate Hbs.
Qed.
