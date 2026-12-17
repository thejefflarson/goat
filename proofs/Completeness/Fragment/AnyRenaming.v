(* Completeness of algorithm W, stage 7.9k (part A): renaming a derivation over
   rows, tags and [match], and moving it between contexts of schemes
   (docs/archive/phase7-proof-plan.md).

   [atyping] is the fragment of [typing] that [qtyping] (Completeness/Fragment/FromTyping.v)
   covers, minus the premises that fix which atoms a derivation names: it asks
   its invented types to be [pf] (no recursive type, no absent entry) and says
   nothing of their atoms, which [qtyping]'s [PQ] asks to be even.  Its
   contexts bind schemes, and a variable is read at an instance of its scheme
   ([instA], Completeness/Fragment/AnySchemes.v).  A [let] reads its bound variable at the
   binding's own type, so it covers a [T_LetMono] at a value as well as at a
   non-value; [AT_LetG] is the [let] that generalizes, reading its variable at
   [gen (pin_ctx Tm G) T1 k rk].  [atyping_mono] moves a derivation to an
   environment that refines its sorts.

   [atyping_al] moves a derivation between contexts whose schemes are
   alpha-variants ([ctx_alA]).  [atyping_ren_mut] renames a derivation along a
   pair of involutions, one on type atoms and one on row atoms, renaming the
   quantifiers of the schemes of its context with it ([rctx_any_schemes]), and moves it to
   a pointwise equal kinding environment, which also gives [atyping_pw].
   Completeness/Fragment/Any.v uses it to bring every invented type to even atoms.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.Subst.
Require Import Goat.Soundness.Sound.
Require Import Goat.Calculus.TagGroups.
Require Import Goat.Inference.Infer.
Require Import Goat.Inference.Substitutions.
Require Import Goat.Completeness.Unifier.BindProp.
Require Import Goat.Completeness.Core.NormalForm.
Require Import Goat.Completeness.Core.Freshen.
Require Import Goat.Completeness.Conversion.ImageClass.
Require Import Goat.Completeness.Fragment.PolyLet.
Require Import Goat.Completeness.Fragment.LetRunState.
Require Import Goat.Completeness.Fragment.FromTyping.
Require Import Goat.Completeness.Fragment.AnySchemes.
Require Import Stdlib.Lists.List.
Import ListNotations.

(* ---- the class ---- *)

Inductive atyping : denv -> ctx -> exp -> typ -> Prop :=
  | AT_Nc : forall D G e T, anc D G e T -> atyping D G e T
  | AT_Conv : forall D G e T T', atyping D G e T -> teq T T' -> atyping D G e T'
with anc : denv -> ctx -> exp -> typ -> Prop :=
  | AT_Var : forall D G x s T, uniq G -> binds x s G -> instA D T s -> anc D G (e_fvar_f x) T
  | AT_Num : forall D G n T, uniq G -> sat D k_Literal T -> pf T -> anc D G (e_num n) T
  | AT_Dec : forall D G d, uniq G -> anc D G (e_dec d) typ_Float
  | AT_True : forall D G, uniq G -> anc D G e_true typ_Bool
  | AT_False : forall D G, uniq G -> anc D G e_false typ_Bool
  | AT_Unit : forall D G, uniq G -> anc D G e_unit typ_Unit
  | AT_Str : forall D G q, uniq G -> anc D G (e_str q) typ_String
  | AT_Abs : forall D G e T1 T2, pf T1 ->
      (forall x, x `notin` dom G `union` fv_exp e ->
         atyping D ((x ~ sch_mono T1) ++ G) (open_exp_wrt_exp e (e_fvar_f x)) T2) ->
      anc D G (e_abs e) (typ_Arrow T1 T2)
  | AT_App : forall D G e1 e2 T1 T2, pf T2 ->
      atyping D G e1 (typ_Arrow T1 T2) -> atyping D G e2 T1 -> anc D G (e_app e1 e2) T2
  | AT_If : forall D G e1 e2 e3 T,
      atyping D G e1 typ_Bool -> atyping D G e2 T -> atyping D G e3 T -> anc D G (e_ite e1 e2 e3) T
  | AT_ToFloat : forall D G e A, sat D k_Literal A -> pf A ->
      atyping D G e A -> anc D G (e_tofloat e) typ_Float
  | AT_Bin : forall D G e1 o e2 A B R, bin_sig D o A B R -> pf A ->
      atyping D G e1 A -> atyping D G e2 B -> anc D G (e_bin e1 o e2) R
  | AT_Let : forall D G e1 e2 T1 T2, (is_gen_value e1 = true -> pf T1) ->
      atyping D G e1 T1 ->
      (forall x, x `notin` dom G `union` fv_exp e2 ->
         atyping D ((x ~ sch_mono T1) ++ G) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
      anc D G (e_let e1 e2) T2
  | AT_LetG : forall D G e1 e2 T1 T2 (k : sort_fn) (rk : rkind_fn) (Tm : typ),
      is_gen_value e1 = true -> pf T1 -> lit_pinned e1 (LVt G Tm T1) k ->
      atyping (LEnv D G Tm T1 k rk) G e1 T1 ->
      (forall x, x `notin` dom G `union` fv_exp e2 ->
         atyping D ((x ~ gen (pin_ctx Tm G) T1 k rk) ++ G) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
      anc D G (e_let e1 e2) T2
  | AT_Letrec : forall D G fs e2 R T (k : sort_fn) (rk : rkind_fn),
      is_fn_group fs = true -> pf (typ_Record R) ->
      (forall p, p `notin` dom G `union` fv_fields fs ->
         aftyping (LEnv D G typ_Unit (typ_Record R) k rk) ((p ~ sch_mono (typ_Record R)) ++ G)
                  (open_fields_wrt_exp fs (e_fvar_f p)) R) ->
      (forall x, x `notin` dom G `union` fv_exp e2 ->
         atyping D ((x ~ gen (pin_ctx typ_Unit G) (typ_Record R) k rk) ++ G) (open_exp_wrt_exp e2 (e_fvar_f x)) T) ->
      anc D G (e_letrec fs e2) T
  | AT_Proj : forall D G e l T R, pf T -> prf R ->
      atyping D G e (typ_Record (row_Ext l T R)) -> anc D G (e_proj e l) T
  | AT_Restrict : forall D G e l T R, pf T -> prf R -> rlacksD D l R = true ->
      atyping D G e (typ_Record (row_Ext l T R)) -> anc D G (e_restrict e l) (typ_Record R)
  | AT_Rec : forall D G fs R, no_meth fs = true -> NoDup (fs_labels fs) -> aftyping D G fs R ->
      anc D G (e_rec fs) (typ_Record R)
  | AT_Con : forall D G w tg e Ts, tg < length (gtags w) -> length Ts = nparams w ->
      pf (typ_Grp w (spine Ts)) -> atyping D G e (tag_payload w Ts tg) ->
      anc D G (e_con w tg e) (typ_Grp w (spine Ts))
  | AT_Match : forall D G w Ts e ars T, length Ts = nparams w -> pf (typ_Grp w (spine Ts)) -> pf T ->
      arms_wf w ars -> atyping D G e (typ_Grp w (spine Ts)) -> aarms D G w Ts T ars ->
      anc D G (e_match w e ars) T
with aftyping : denv -> ctx -> fields -> row -> Prop :=
  | AF_nil : forall D G, uniq G -> aftyping D G fs_nil row_Empty
  | AF_cons : forall D G l e T fs R,
      atyping D G e T -> aftyping D G fs R -> aftyping D G (fs_cons l e fs) (row_Ext l T R)
with aarms : denv -> ctx -> gdecl -> list typ -> typ -> arms -> Prop :=
  | AA_nil : forall D G w Ts T, aarms D G w Ts T arms_nil
  | AA_else : forall D G w Ts T e, atyping D G e T -> aarms D G w Ts T (arms_else e)
  | AA_cons : forall D G w Ts T tg e rest,
      (forall x, x `notin` dom G `union` fv_exp e ->
         atyping D ((x ~ sch_mono (tag_payload w Ts tg)) ++ G) (open_exp_wrt_exp e (e_fvar_f x)) T) ->
      aarms D G w Ts T rest -> aarms D G w Ts T (arms_cons tg e rest).

Scheme atyping_ind' := Induction for atyping Sort Prop
  with anc_ind' := Induction for anc Sort Prop
  with aftyping_ind' := Induction for aftyping Sort Prop
  with aarms_ind' := Induction for aarms Sort Prop.
Combined Scheme atyping_mutind from atyping_ind', anc_ind', aftyping_ind', aarms_ind'.

(* ---- a derivation moves to an environment that refines its sorts ---- *)

Lemma instA_mono : forall D D' T s, env_mono D D' -> instA D T s -> instA D' T s.
Proof.
  intros D D' T s Hm (st & sr & H1 & H2 & H3 & H4 & H5 & H6).
  exists st, sr. refine (conj H1 (conj H2 (conj H3 (conj _ (conj _ H6))))).
  - intros a Ha. destruct (H4 a Ha) as [A B]. exact (conj (sat_mono _ _ _ _ Hm A) B).
  - intros r Hr. destruct (H5 r Hr) as [A B]. exact (conj (rkok_mono _ _ _ _ Hm A) B).
Qed.

Lemma bin_sig_mono : forall D D' o A B R, env_mono D D' -> bin_sig D o A B R -> bin_sig D' o A B R.
Proof.
  intros D D' o A B R Hm H. inversion H; subst.
  - apply sig_ring; [ assumption | exact (sat_mono _ _ _ _ Hm H1) ].
  - apply sig_quot. exact (sat_mono _ _ _ _ Hm H0).
  - apply sig_whole; [ assumption | exact (sat_mono _ _ _ _ Hm H1) ].
  - apply sig_cmp; [ assumption | exact (sat_mono _ _ _ _ Hm H1) ].
Qed.

Lemma env_mono_of_eq : forall D D2, denv_eq D D2 -> env_mono D D2.
Proof.
  intros D D2 [H1 H2]. split; intro a; left; [ symmetry; apply H1 | symmetry; apply H2 ].
Qed.

Theorem atyping_mono_mut :
  (forall D G e T, atyping D G e T -> forall D', env_mono D D' -> atyping D' G e T) /\
  (forall D G e T, anc D G e T -> forall D', env_mono D D' -> anc D' G e T) /\
  (forall D G fs R, aftyping D G fs R -> forall D', env_mono D D' -> aftyping D' G fs R) /\
  (forall D G w Ts T ars, aarms D G w Ts T ars -> forall D', env_mono D D' -> aarms D' G w Ts T ars).
Proof.
  apply (atyping_mutind (fun D G e T _ => forall D', env_mono D D' -> atyping D' G e T)
           (fun D G e T _ => forall D', env_mono D D' -> anc D' G e T)
           (fun D G fs R _ => forall D', env_mono D D' -> aftyping D' G fs R)
           (fun D G w Ts T ars _ => forall D', env_mono D D' -> aarms D' G w Ts T ars)).
  - intros D G e T _ IH D' Hm. exact (AT_Nc D' G e T (IH D' Hm)).
  - intros D G e T T' _ IH Ht D' Hm. exact (AT_Conv D' G e T T' (IH D' Hm) Ht).
  - intros D G x s T Hu Hb Hi D' Hm. exact (AT_Var D' G x s T Hu Hb (instA_mono _ _ _ _ Hm Hi)).
  - intros D G n T Hu Hs Hp D' Hm. exact (AT_Num D' G n T Hu (sat_mono _ _ _ _ Hm Hs) Hp).
  - intros D G d Hu D' Hm. exact (AT_Dec D' G d Hu).
  - intros D G Hu D' Hm. exact (AT_True D' G Hu).
  - intros D G Hu D' Hm. exact (AT_False D' G Hu).
  - intros D G Hu D' Hm. exact (AT_Unit D' G Hu).
  - intros D G q Hu D' Hm. exact (AT_Str D' G q Hu).
  - intros D G e T1 T2 Hp _ IH D' Hm. exact (AT_Abs D' G e T1 T2 Hp (fun x Hx => IH x Hx D' Hm)).
  - intros D G e1 e2 T1 T2 Hp _ IH1 _ IH2 D' Hm. exact (AT_App D' G e1 e2 T1 T2 Hp (IH1 D' Hm) (IH2 D' Hm)).
  - intros D G e1 e2 e3 T _ IH1 _ IH2 _ IH3 D' Hm. exact (AT_If D' G e1 e2 e3 T (IH1 D' Hm) (IH2 D' Hm) (IH3 D' Hm)).
  - intros D G e A Hs Hp _ IH D' Hm. exact (AT_ToFloat D' G e A (sat_mono _ _ _ _ Hm Hs) Hp (IH D' Hm)).
  - intros D G e1 o e2 A B R Hs Hp _ IH1 _ IH2 D' Hm.
    exact (AT_Bin D' G e1 o e2 A B R (bin_sig_mono _ _ _ _ _ _ Hm Hs) Hp (IH1 D' Hm) (IH2 D' Hm)).
  - intros D G e1 e2 T1 T2 Hv _ IH1 _ IH2 D' Hm. exact (AT_Let D' G e1 e2 T1 T2 Hv (IH1 D' Hm) (fun x Hx => IH2 x Hx D' Hm)).
  - intros D G e1 e2 T1 T2 k rk Tm Hg Hp Hl _ IH1 _ IH2 D' Hm.
    exact (AT_LetG D' G e1 e2 T1 T2 k rk Tm Hg Hp Hl (IH1 _ (LEnv_mono D D' G Tm T1 k rk Hm)) (fun x Hx => IH2 x Hx D' Hm)).
  - intros D G fs e2 R T k rk Hfg Hp _ IHf _ IHb D' Hm.
    exact (AT_Letrec D' G fs e2 R T k rk Hfg Hp
             (fun p Hp0 => IHf p Hp0 _ (LEnv_mono D D' G typ_Unit (typ_Record R) k rk Hm)) (fun x Hx => IHb x Hx D' Hm)).
  - intros D G e l T R Hp Hr _ IH D' Hm. exact (AT_Proj D' G e l T R Hp Hr (IH D' Hm)).
  - intros D G e l T R Hp Hr Hl _ IH D' Hm.
    exact (AT_Restrict D' G e l T R Hp Hr (rlacksD_mono _ _ _ _ Hm Hl) (IH D' Hm)).
  - intros D G fs R Hn Hd _ IH D' Hm. exact (AT_Rec D' G fs R Hn Hd (IH D' Hm)).
  - intros D G w tg e Ts Htg Hlen Hp _ IH D' Hm. exact (AT_Con D' G w tg e Ts Htg Hlen Hp (IH D' Hm)).
  - intros D G w Ts e ars T Hlen Hp HpT Hwf _ IH _ IHA D' Hm.
    exact (AT_Match D' G w Ts e ars T Hlen Hp HpT Hwf (IH D' Hm) (IHA D' Hm)).
  - intros D G Hu D' Hm. exact (AF_nil D' G Hu).
  - intros D G l e T fs R _ IH1 _ IH2 D' Hm. exact (AF_cons D' G l e T fs R (IH1 D' Hm) (IH2 D' Hm)).
  - intros D G w Ts T D' Hm. exact (AA_nil D' G w Ts T).
  - intros D G w Ts T e _ IH D' Hm. exact (AA_else D' G w Ts T e (IH D' Hm)).
  - intros D G w Ts T tg e rest Hb IHb _ IHr D' Hm.
    exact (AA_cons D' G w Ts T tg e rest (fun x Hx => IHb x Hx D' Hm) (IHr D' Hm)).
Qed.

Theorem atyping_mono : forall D G e T, atyping D G e T -> forall D', env_mono D D' -> atyping D' G e T.
Proof. intros D G e T. exact (proj1 atyping_mono_mut D G e T). Qed.

Theorem atyping_pw : forall D G e T, atyping D G e T -> forall D2, denv_eq D D2 -> atyping D2 G e T.
Proof. intros D G e T H D2 HD. exact (atyping_mono _ _ _ _ H _ (env_mono_of_eq _ _ HD)). Qed.

(* ---- a derivation moves between contexts whose schemes are alike ---- *)

Theorem atyping_al_mut :
  (forall D G e T, atyping D G e T -> forall G', ctx_alA G G' -> atyping D G' e T) /\
  (forall D G e T, anc D G e T -> forall G', ctx_alA G G' -> anc D G' e T) /\
  (forall D G fs R, aftyping D G fs R -> forall G', ctx_alA G G' -> aftyping D G' fs R) /\
  (forall D G w Ts T ars, aarms D G w Ts T ars -> forall G', ctx_alA G G' -> aarms D G' w Ts T ars).
Proof.
  apply (atyping_mutind (fun D G e T _ => forall G', ctx_alA G G' -> atyping D G' e T)
           (fun D G e T _ => forall G', ctx_alA G G' -> anc D G' e T)
           (fun D G fs R _ => forall G', ctx_alA G G' -> aftyping D G' fs R)
           (fun D G w Ts T ars _ => forall G', ctx_alA G G' -> aarms D G' w Ts T ars)).
  - intros D G e T _ IH G' HG. exact (AT_Nc D G' e T (IH G' HG)).
  - intros D G e T T' _ IH Ht G' HG. exact (AT_Conv D G' e T T' (IH G' HG) Ht).
  - intros D G x s T Hu Hb Hi G' HG. destruct (ctx_alA_binds _ _ _ _ HG Hb) as (s' & Hb' & (_ & _ & Hp)).
    exact (AT_Var D G' x s' T (ctx_alA_uniq _ _ HG Hu) Hb' (Hp D T Hi)).
  - intros D G n T Hu Hs Hp G' HG. exact (AT_Num D G' n T (ctx_alA_uniq _ _ HG Hu) Hs Hp).
  - intros D G d Hu G' HG. exact (AT_Dec D G' d (ctx_alA_uniq _ _ HG Hu)).
  - intros D G Hu G' HG. exact (AT_True D G' (ctx_alA_uniq _ _ HG Hu)).
  - intros D G Hu G' HG. exact (AT_False D G' (ctx_alA_uniq _ _ HG Hu)).
  - intros D G Hu G' HG. exact (AT_Unit D G' (ctx_alA_uniq _ _ HG Hu)).
  - intros D G q Hu G' HG. exact (AT_Str D G' q (ctx_alA_uniq _ _ HG Hu)).
  - intros D G e T1 T2 Hp _ IH G' HG. apply AT_Abs; [ exact Hp | ].
    intros x Hx. pose proof (ctx_alA_dom _ _ HG) as Hd.
    assert (Hx' : x `notin` dom G `union` fv_exp e) by fsetdec.
    exact (IH x Hx' _ (ctx_alA_cons x _ _ _ _ (sch_alA_refl _) HG)).
  - intros D G e1 e2 T1 T2 Hp _ IH1 _ IH2 G' HG.
    exact (AT_App D G' e1 e2 T1 T2 Hp (IH1 G' HG) (IH2 G' HG)).
  - intros D G e1 e2 e3 T _ IH1 _ IH2 _ IH3 G' HG.
    exact (AT_If D G' e1 e2 e3 T (IH1 G' HG) (IH2 G' HG) (IH3 G' HG)).
  - intros D G e A Hs Hp _ IH G' HG. exact (AT_ToFloat D G' e A Hs Hp (IH G' HG)).
  - intros D G e1 o e2 A B R Hs Hp _ IH1 _ IH2 G' HG.
    exact (AT_Bin D G' e1 o e2 A B R Hs Hp (IH1 G' HG) (IH2 G' HG)).
  - intros D G e1 e2 T1 T2 Hv _ IH1 _ IH2 G' HG.
    refine (AT_Let D G' e1 e2 T1 T2 Hv (IH1 G' HG) _).
    intros x Hx. pose proof (ctx_alA_dom _ _ HG) as Hd.
    assert (Hx' : x `notin` dom G `union` fv_exp e2) by fsetdec.
    exact (IH2 x Hx' _ (ctx_alA_cons x _ _ _ _ (sch_alA_refl _) HG)).
  - intros D G e1 e2 T1 T2 k rk Tm Hg Hp Hl _ IH1 _ IH2 G' HG.
    pose proof (ctx_alA_ftv _ _ HG) as Hf. pose proof (ctx_alA_frv _ _ HG) as Hfr.
    refine (AT_LetG D G' e1 e2 T1 T2 k rk Tm Hg Hp _ _ _).
    + intros Hc a Ha. exact (Hl Hc a (proj2 (LVt_ctx_eq G G' Tm T1 Hf a) Ha)).
    + exact (atyping_pw _ _ _ _ (IH1 G' HG) _ (LEnv_ctx_eq D G G' Tm T1 k rk Hf Hfr)).
    + intros x Hx. pose proof (ctx_alA_dom _ _ HG) as Hd.
      assert (Hx' : x `notin` dom G `union` fv_exp e2) by fsetdec.
      exact (IH2 x Hx' _ (ctx_alA_cons x _ _ _ _ (sch_alA_equiv _ _ (gen_ctx_equiv_any_schemes G G' Tm T1 k rk Hf Hfr)) HG)).
  - intros D G fs e2 R T k rk Hfg Hp _ IHf _ IHb G' HG.
    pose proof (ctx_alA_ftv _ _ HG) as Hf. pose proof (ctx_alA_frv _ _ HG) as Hfr.
    refine (AT_Letrec D G' fs e2 R T k rk Hfg Hp _ _).
    + intros p Hp0. pose proof (ctx_alA_dom _ _ HG) as Hd.
      assert (Hp1 : p `notin` dom G `union` fv_fields fs) by fsetdec.
      exact (proj1 (proj2 (proj2 atyping_mono_mut)) _ _ _ _
               (IHf p Hp1 _ (ctx_alA_cons p _ _ _ _ (sch_alA_refl _) HG)) _
               (env_mono_of_eq _ _ (LEnv_ctx_eq D G G' typ_Unit (typ_Record R) k rk Hf Hfr))).
    + intros x Hx. pose proof (ctx_alA_dom _ _ HG) as Hd.
      assert (Hx' : x `notin` dom G `union` fv_exp e2) by fsetdec.
      exact (IHb x Hx' _ (ctx_alA_cons x _ _ _ _ (sch_alA_equiv _ _ (gen_ctx_equiv_any_schemes G G' typ_Unit (typ_Record R) k rk Hf Hfr)) HG)).
  - intros D G e l T R Hp Hr _ IH G' HG. exact (AT_Proj D G' e l T R Hp Hr (IH G' HG)).
  - intros D G e l T R Hp Hr Hl _ IH G' HG. exact (AT_Restrict D G' e l T R Hp Hr Hl (IH G' HG)).
  - intros D G fs R Hn Hd _ IH G' HG. exact (AT_Rec D G' fs R Hn Hd (IH G' HG)).
  - intros D G w tg e Ts Htg Hlen Hp _ IH G' HG. exact (AT_Con D G' w tg e Ts Htg Hlen Hp (IH G' HG)).
  - intros D G w Ts e ars T Hlen Hp HpT Hwf _ IH _ IHA G' HG.
    exact (AT_Match D G' w Ts e ars T Hlen Hp HpT Hwf (IH G' HG) (IHA G' HG)).
  - intros D G Hu G' HG. exact (AF_nil D G' (ctx_alA_uniq _ _ HG Hu)).
  - intros D G l e T fs R _ IH1 _ IH2 G' HG. exact (AF_cons D G' l e T fs R (IH1 G' HG) (IH2 G' HG)).
  - intros D G w Ts T G' HG. exact (AA_nil D G' w Ts T).
  - intros D G w Ts T e _ IH G' HG. exact (AA_else D G' w Ts T e (IH G' HG)).
  - intros D G w Ts T tg e rest Hb IHb _ IHr G' HG.
    refine (AA_cons D G' w Ts T tg e rest _ (IHr G' HG)).
    intros x Hx. pose proof (ctx_alA_dom _ _ HG) as Hd.
    assert (Hx' : x `notin` dom G `union` fv_exp e) by fsetdec.
    exact (IHb x Hx' _ (ctx_alA_cons x _ _ _ _ (sch_alA_refl _) HG)).
Qed.

Theorem atyping_al : forall D G e T, atyping D G e T -> forall G', ctx_alA G G' -> atyping D G' e T.
Proof. intros D G e T. exact (proj1 atyping_al_mut D G e T). Qed.

(* A monotype pushed under a renamed context. *)
Lemma atyping_al_mono : forall gt gr D G x T1 e T,
  atyping D ((x ~ rsch gt gr (sch_mono T1)) ++ rctx_any_schemes gt gr G) e T ->
  atyping D ((x ~ sch_mono (rxp gt gr T1)) ++ rctx_any_schemes gt gr G) e T.
Proof.
  intros gt gr D G x T1 e T H.
  exact (atyping_al _ _ _ _ H _ (ctx_alA_cons x _ _ _ _ (sch_alA_rsch_mono gt gr T1) (ctx_alA_refl _))).
Qed.

(* ---- renaming a derivation ---- *)

Theorem atyping_ren_mut : forall gt gr, inv gt -> inv gr ->
  (forall D G e T, atyping D G e T -> forall D', denv_eq (dperm gt gr D) D' ->
     atyping D' (rctx_any_schemes gt gr G) e (rxp gt gr T)) /\
  (forall D G e T, anc D G e T -> forall D', denv_eq (dperm gt gr D) D' ->
     anc D' (rctx_any_schemes gt gr G) e (rxp gt gr T)) /\
  (forall D G fs R, aftyping D G fs R -> forall D', denv_eq (dperm gt gr D) D' ->
     aftyping D' (rctx_any_schemes gt gr G) fs (rxpr gt gr R)) /\
  (forall D G w Ts T ars, aarms D G w Ts T ars -> forall D', denv_eq (dperm gt gr D) D' ->
     aarms D' (rctx_any_schemes gt gr G) w (map (rxp gt gr) Ts) (rxp gt gr T) ars).
Proof.
  intros gt gr Ht Hr.
  apply (atyping_mutind (fun D G e T _ => forall D', denv_eq (dperm gt gr D) D' -> atyping D' (rctx_any_schemes gt gr G) e (rxp gt gr T))
           (fun D G e T _ => forall D', denv_eq (dperm gt gr D) D' -> anc D' (rctx_any_schemes gt gr G) e (rxp gt gr T))
           (fun D G fs R _ => forall D', denv_eq (dperm gt gr D) D' -> aftyping D' (rctx_any_schemes gt gr G) fs (rxpr gt gr R))
           (fun D G w Ts T ars _ => forall D', denv_eq (dperm gt gr D) D' ->
              aarms D' (rctx_any_schemes gt gr G) w (map (rxp gt gr) Ts) (rxp gt gr T) ars)).
  - intros D G e T _ IH D' HD. exact (AT_Nc D' _ e _ (IH D' HD)).
  - intros D G e T T' _ IH Ht' D' HD.
    exact (AT_Conv D' _ e (rxp gt gr T) (rxp gt gr T') (IH D' HD) (teq_rxp gt gr _ _ Ht')).
  - intros D G x s T Hu Hb Hi D' HD.
    exact (AT_Var D' _ x _ _ (uniq_rctx_any_schemes gt gr _ Hu) (binds_rctx_any_schemes gt gr x s G Hb) (instA_rsch gt gr D D' T s Ht Hr HD Hi)).
  - intros D G n T Hu Hs Hp D' HD.
    exact (AT_Num D' _ n _ (uniq_rctx_any_schemes gt gr _ Hu) (sat_rxp gt gr D D' _ _ Ht Hr HD Hs) (pf_rxp gt gr _ Hp)).
  - intros D G d Hu D' HD. exact (AT_Dec D' _ d (uniq_rctx_any_schemes gt gr _ Hu)).
  - intros D G Hu D' HD. exact (AT_True D' _ (uniq_rctx_any_schemes gt gr _ Hu)).
  - intros D G Hu D' HD. exact (AT_False D' _ (uniq_rctx_any_schemes gt gr _ Hu)).
  - intros D G Hu D' HD. exact (AT_Unit D' _ (uniq_rctx_any_schemes gt gr _ Hu)).
  - intros D G q Hu D' HD. exact (AT_Str D' _ q (uniq_rctx_any_schemes gt gr _ Hu)).
  - intros D G e T1 T2 Hp _ IH D' HD. rewrite rxp_arrow. apply AT_Abs; [ exact (pf_rxp gt gr _ Hp) | ].
    intros x Hx. rewrite dom_rctx in Hx. exact (atyping_al_mono gt gr D' G x T1 _ _ (IH x Hx D' HD)).
  - intros D G e1 e2 T1 T2 Hp _ IH1 _ IH2 D' HD.
    exact (AT_App D' _ e1 e2 (rxp gt gr T1) (rxp gt gr T2) (pf_rxp gt gr _ Hp) (IH1 D' HD) (IH2 D' HD)).
  - intros D G e1 e2 e3 T _ IH1 _ IH2 _ IH3 D' HD.
    exact (AT_If D' _ e1 e2 e3 _ (IH1 D' HD) (IH2 D' HD) (IH3 D' HD)).
  - intros D G e A Hs Hp _ IH D' HD.
    exact (AT_ToFloat D' _ e (rxp gt gr A) (sat_rxp gt gr D D' _ _ Ht Hr HD Hs) (pf_rxp gt gr _ Hp) (IH D' HD)).
  - intros D G e1 o e2 A B R Hs Hp _ IH1 _ IH2 D' HD.
    exact (AT_Bin D' _ e1 o e2 (rxp gt gr A) (rxp gt gr B) (rxp gt gr R) (bin_sig_rxp gt gr D D' o A B R Ht Hr HD Hs)
             (pf_rxp gt gr _ Hp) (IH1 D' HD) (IH2 D' HD)).
  - intros D G e1 e2 T1 T2 Hv _ IH1 _ IH2 D' HD.
    refine (AT_Let D' _ e1 e2 (rxp gt gr T1) (rxp gt gr T2) (fun Hg1 => pf_rxp gt gr _ (Hv Hg1)) (IH1 D' HD) _).
    intros x Hx. rewrite dom_rctx in Hx. exact (atyping_al_mono gt gr D' G x T1 _ _ (IH2 x Hx D' HD)).
  - intros D G e1 e2 T1 T2 k rk Tm Hg Hp Hl _ IH1 _ IH2 D' HD.
    refine (AT_LetG D' _ e1 e2 (rxp gt gr T1) (rxp gt gr T2) (fun a => k (gt a)) (fun r => rk (gr r)) (rxp gt gr Tm)
              Hg (pf_rxp gt gr _ Hp) _ _ _).
    + intros Hc a Ha. exact (Hl Hc _ (proj1 (LVt_rctx gt gr G Tm T1 a Ht) Ha)).
    + exact (IH1 _ (LEnv_dperm gt gr D D' G Tm T1 k rk Ht Hr HD)).
    + intros x Hx. rewrite dom_rctx in Hx.
      exact (atyping_al _ _ _ _ (IH2 x Hx D' HD) _
               (ctx_alA_cons x _ _ _ _ (sch_alA_equiv _ _ (gen_rsch_equiv gt gr Tm G T1 k rk Ht Hr)) (ctx_alA_refl _))).
  - intros D G fs e2 R T k rk Hfg Hp _ IHf _ IHb D' HD.
    refine (AT_Letrec D' _ fs e2 (rxpr gt gr R) (rxp gt gr T) (fun a => k (gt a)) (fun r => rk (gr r)) Hfg _ _ _).
    + rewrite <- rxp_record. exact (pf_rxp gt gr _ Hp).
    + intros p Hp0. rewrite dom_rctx in Hp0.
      pose proof (IHf p Hp0 _ (LEnv_dperm gt gr D D' G typ_Unit (typ_Record R) k rk Ht Hr HD)) as H1.
      change (rxp gt gr (typ_Record R)) with (typ_Record (rxpr gt gr R)) in H1.
      exact (proj1 (proj2 (proj2 atyping_al_mut)) _ _ _ _ H1 _
               (ctx_alA_cons p _ _ _ _ (sch_alA_rsch_mono gt gr (typ_Record R)) (ctx_alA_refl _))).
    + intros x Hx. rewrite dom_rctx in Hx.
      change (rxp gt gr (typ_Record R)) with (typ_Record (rxpr gt gr R)) in IHb.
      exact (atyping_al _ _ _ _ (IHb x Hx D' HD) _
               (ctx_alA_cons x _ _ _ _ (sch_alA_equiv _ _ (gen_rsch_equiv gt gr typ_Unit G (typ_Record R) k rk Ht Hr)) (ctx_alA_refl _))).
  - intros D G e l T R Hp Hpr _ IH D' HD.
    exact (AT_Proj D' _ e l (rxp gt gr T) (rxpr gt gr R) (pf_rxp gt gr _ Hp) (prf_rxpr gt gr _ Hpr) (IH D' HD)).
  - intros D G e l T R Hp Hpr Hl _ IH D' HD. rewrite rxp_record.
    exact (AT_Restrict D' _ e l (rxp gt gr T) (rxpr gt gr R) (pf_rxp gt gr _ Hp) (prf_rxpr gt gr _ Hpr)
             (rlacks_rxp gt gr D D' l R Hr HD Hl) (IH D' HD)).
  - intros D G fs R Hn Hd _ IH D' HD. rewrite rxp_record. exact (AT_Rec D' _ fs _ Hn Hd (IH D' HD)).
  - intros D G w tg e Ts Htg Hlen Hp _ IH D' HD. rewrite rxp_grp.
    refine (AT_Con D' _ w tg e (map (rxp gt gr) Ts) Htg _ _ _).
    + rewrite length_map. exact Hlen.
    + rewrite <- rxp_grp. exact (pf_rxp gt gr _ Hp).
    + rewrite <- rxp_tag_payload. exact (IH D' HD).
  - intros D G w Ts e ars T Hlen Hp HpT Hwf _ IH _ IHA D' HD.
    refine (AT_Match D' _ w (map (rxp gt gr) Ts) e ars (rxp gt gr T) _ _ (pf_rxp gt gr _ HpT) Hwf _ (IHA D' HD)).
    + rewrite length_map. exact Hlen.
    + rewrite <- rxp_grp. exact (pf_rxp gt gr _ Hp).
    + rewrite <- rxp_grp. exact (IH D' HD).
  - intros D G Hu D' HD. exact (AF_nil D' _ (uniq_rctx_any_schemes gt gr _ Hu)).
  - intros D G l e T fs R _ IH1 _ IH2 D' HD.
    exact (AF_cons D' _ l e (rxp gt gr T) fs (rxpr gt gr R) (IH1 D' HD) (IH2 D' HD)).
  - intros D G w Ts T D' HD. exact (AA_nil D' _ w _ _).
  - intros D G w Ts T e _ IH D' HD. exact (AA_else D' _ w _ _ e (IH D' HD)).
  - intros D G w Ts T tg e rest Hb IHb _ IHr D' HD.
    refine (AA_cons D' _ w _ _ tg e rest _ (IHr D' HD)).
    intros x Hx. rewrite dom_rctx in Hx. rewrite <- rxp_tag_payload.
    exact (atyping_al_mono gt gr D' G x _ _ _ (IHb x Hx D' HD)).
Qed.

Theorem atyping_ren : forall gt gr D G e T, inv gt -> inv gr -> atyping D G e T ->
  forall D', denv_eq (dperm gt gr D) D' -> atyping D' (rctx_any_schemes gt gr G) e (rxp gt gr T).
Proof. intros gt gr D G e T Ht Hr H. exact (proj1 (atyping_ren_mut gt gr Ht Hr) D G e T H). Qed.

Lemma rxp_id : forall T, rxp (fun a => a) (fun a => a) T = T.
Proof. intros T. apply rxp_fix; intros a _; reflexivity. Qed.

