(* Type and row substitution preserves typing. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Calculus.TagGroups.
Require Import Goat.Calculus.RecordArithmetic.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.SpreadRestrict.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.Subst.
Require Import Goat.Calculus.Freshening.
Require Import Goat.Calculus.SubstHM.
Require Import Stdlib.Lists.List.
Import ListNotations.
Require Import Goat.Soundness.SchemeSubst.
Require Import Goat.Soundness.ContextSubst.

(* ======================================================================
   THE HARD IDEA: why polymorphic [let] makes substitution tricky
   ======================================================================

   Polymorphism.  In goat you can write
       let id = fun x => x in ... id 1 ... id true ...
   The same [id] is used at type "number -> number" and at "bool -> bool".
   That works because [let] gives its name a TYPE SCHEME, not a single type.
   A scheme is a type with some of its type variables marked "for any".  The
   scheme of [id] is "for any a, a -> a", and every use picks its own [a].
   Picking a concrete type for each "for any" variable is called INSTANTIATING
   the scheme ([inst]); the variables you are free to pick are the
   QUANTIFIED ones.

   Sorts.  A quantified variable also has a SORT: [Any] (any type), [Numeric]
   or [Literal] (Int or Float).  The scheme of [fun x => x + x] is
   "for any a of sort Numeric, a -> a", and an instance must pick a type of
   that sort.  A kinding environment [D] gives the sort of every free
   variable; the bound term of a [let] is typed under [D] extended with the
   sorts the scheme records ([ext]), so the variables it generalizes carry
   exactly those sorts while it is checked.  A substitution has to respect
   sorts: it must send a variable of sort [k] to a type of sort [k]
   ([kres]).

   Where do the quantified variables come from?  At [let x = e1 in e2], goat
   finds the type [T1] of [e1] and GENERALIZES it ([gen G T1 k]): every type
   variable in [T1] that does not also appear in the context [G] becomes
   "for any".  (Variables that do appear in [G] are pinned down by the rest
   of the program, so they may not be freely chosen.)

   Substitution.  Our big lemma is about SUBSTITUTION: plugging a type in for a
   type variable everywhere, say "replace a by number".  We want:
       if [e] has type [T] in context [G], then after substituting, [e] has
       the substituted type in the substituted context.
   Every typing rule is routine to push the substitution through, EXCEPT [T_Let],
   because of VARIABLE CAPTURE.

   Capture, with a small example.  Suppose a let-bound scheme is
   "for any b, b -> c" (here [c] is pinned, [b] is quantified).  Now substitute
   "replace c by b" (some type that happens to mention a variable named [b]).
   The naive result is "for any b, b -> b".  That is WRONG: the [b] we
   inserted was a different, ordinary variable, but the existing "for any b"
   grabbed it and turned "a function from b to the pinned c" into "the
   identity function type, usable at every type".  The quantifier CAPTURED
   a variable it should not own.

   The cure is a standard trick from logic (it is the same as renaming a
   loop variable, [for i] to [for j], when [i] clashes).  Before substituting
   we RENAME the quantified variables of each [let] to FRESH ones: names that
   do not occur anywhere in the substitution, the context, or the context we
   are moving to.  Once the quantified variables are fresh, the substitution
   cannot hit them and cannot capture anything.  The fresh names carry the
   sorts of the names they replace, in the extended environment the bound
   term is typed under; outside the finite support of the environment every
   name is [Any], so a name moved onto a fresh one never loses a constraint.

   How the proof carries this out.  Inside the [T_Let] case below we:
     (1) pick the renamings [g] (for type variables) and [gr] (for row
         variables, which stand for "the rest of a record's fields"), via
         [mk_rename], avoiding a set [Bav] of all names to stay away from;
     (2) show the renamed quantifiers really are fresh (the [HgF], [Hnc*]
         facts), so no capture;
     (3) show the substituted scheme [casch] still has all the instances the
         original had ([casch_inst]) -- uses of the let-bound name keep
         working;
     (4) show that scheme equals what [gen] would produce in the new context
         ([casch_gen_sch_equiv]) -- so the result is again a legal [T_Let].
   ====================================================================== *)

(* Adding a monomorphic binding keeps the substitution's image compatible. *)
Lemma tr_compat_cons_mono : forall st sr G G' x T,
  tr_compat st sr G G' ->
  tr_compat st sr ((x ~ sch_mono T) ++ G) ((x ~ sch_mono (ap_typ st sr T)) ++ G').
Proof.
  intros st sr G G' x T [HcT [HcFr [HcRt HcRfr]]].
  unfold tr_compat; simpl. repeat split.
  - intros a Ha. rewrite AtomSetFacts.union_iff in Ha. destruct Ha as [Ha|Ha].
    + rewrite ftv_sch_mono in Ha. intros z Hz. apply AtomSetFacts.union_iff. left.
      rewrite ftv_sch_mono. apply (ftv_ap_in1 st sr T z a); [ exact Ha | exact Hz ].
    + intros z Hz. apply AtomSetFacts.union_iff. right. apply (HcT a Ha). exact Hz.
  - intros a Ha. rewrite AtomSetFacts.union_iff in Ha. destruct Ha as [Ha|Ha].
    + rewrite ftv_sch_mono in Ha. intros z Hz. apply AtomSetFacts.union_iff. left.
      rewrite frv_sch_mono. apply (frv_ap_in1 st sr T z a); [ exact Ha | exact Hz ].
    + intros z Hz. apply AtomSetFacts.union_iff. right. apply (HcFr a Ha). exact Hz.
  - intros r Hr. rewrite AtomSetFacts.union_iff in Hr. destruct Hr as [Hr|Hr].
    + rewrite frv_sch_mono in Hr. intros z Hz. apply AtomSetFacts.union_iff. left.
      rewrite ftv_sch_mono. apply (ftv_ap_in2 st sr T z r); [ exact Hr | exact Hz ].
    + intros z Hz. apply AtomSetFacts.union_iff. right. apply (HcRt r Hr). exact Hz.
  - intros r Hr. rewrite AtomSetFacts.union_iff in Hr. destruct Hr as [Hr|Hr].
    + rewrite frv_sch_mono in Hr. intros z Hz. apply AtomSetFacts.union_iff. left.
      rewrite frv_sch_mono. apply (frv_ap_in2 st sr T z r); [ exact Hr | exact Hz ].
    + intros z Hz. apply AtomSetFacts.union_iff. right. apply (HcRfr r Hr). exact Hz.
Qed.

(* An environment that is [Any] outside [S] stays so, outside [S] and the
   extension's atoms, once extended; and a type that satisfies a sort keeps
   satisfying it when the extension only touches atoms outside [S]. *)
Lemma supp_ok_ext : forall D S V k, supp_ok D S -> supp_ok (ext D V k) (S `union` V).
Proof.
  intros D S V k Hs a Ha. unfold ext. simpl.
  destruct (AtomSetImpl.mem a V) eqn:Em.
  - apply AtomSetFacts.mem_iff in Em. exfalso. apply Ha. fsetdec.
  - apply Hs. fsetdec.
Qed.

Lemma supp_ok_extr : forall D S V rk, supp_ok D S -> supp_ok (extr D V rk) (S `union` V).
Proof.
  intros D S V rk Hs a Ha. unfold extr. simpl.
  destruct (AtomSetImpl.mem a V) eqn:Em.
  - apply AtomSetFacts.mem_iff in Em. exfalso. apply Ha. fsetdec.
  - apply Hs. fsetdec.
Qed.

Lemma supp_ok_sub : forall D S S2, supp_ok D S -> S [<=] S2 -> supp_ok D S2.
Proof. intros D S S2 H Hs a Ha. apply H. intro Hc. apply Ha. apply Hs. exact Hc. Qed.

Lemma supp_ok_ext2 : forall D S V k Vr rk, supp_ok D S ->
  supp_ok (extr (ext D V k) Vr rk) (S `union` V `union` Vr).
Proof.
  intros D S V k Vr rk H. eapply supp_ok_sub; [ apply supp_ok_extr; apply supp_ok_ext; exact H | ].
  intros a Ha. fsetdec.
Qed.

(* An environment that gives variables outside a finite support their
   unconstrained kind and then adds constraints on atoms of that support only
   keeps every satisfied sort and every lacked label: an atom it changes was
   unconstrained before. *)
Definition env_mono (D D2 : denv) : Prop :=
  (forall a, D2 a = D a \/ D a = k_Any) /\
  (forall r, drk D2 r = drk D r \/ drk D r = rk_any).

Lemma env_mono_trans : forall D1 D2 D3, env_mono D1 D2 -> env_mono D2 D3 -> env_mono D1 D3.
Proof.
  intros D1 D2 D3 [A1 B1] [A2 B2]. split.
  - intros a. destruct (A2 a) as [E2|E2]; destruct (A1 a) as [E1|E1];
      first [ (left; congruence) | (right; exact E1) | (right; congruence) ].
  - intros r. destruct (B2 r) as [E2|E2]; destruct (B1 r) as [E1|E1];
      first [ (left; congruence) | (right; exact E1) | (right; congruence) ].
Qed.

Lemma env_mono_ext_d : forall (D : denv) V (k : sort_fn), (forall a, a `in` V -> D a = k_Any) -> env_mono D (ext D V k).
Proof.
  intros D V k H. split.
  - intros a. unfold ext. simpl. destruct (AtomSetImpl.mem a V) eqn:Em.
    + apply AtomSetFacts.mem_iff in Em. right. apply H. exact Em.
    + left. reflexivity.
  - intros r. left. reflexivity.
Qed.

Lemma env_mono_extr_d : forall (D : denv) V (rk : rkind_fn), (forall r, r `in` V -> drk D r = rk_any) -> env_mono D (extr D V rk).
Proof.
  intros D V rk H. split.
  - intros a. left. reflexivity.
  - intros r. unfold extr. simpl. destruct (AtomSetImpl.mem r V) eqn:Em.
    + apply AtomSetFacts.mem_iff in Em. right. apply H. exact Em.
    + left. reflexivity.
Qed.

Lemma sat_mono_mut : forall D D2, env_mono D D2 ->
  (forall T, (forall k0, sat D k0 T -> sat D2 k0 T) /\
             (forall w j, spine_sat D w j T -> spine_sat D2 w j T)) /\
  (forall R k1, rsat D k1 R -> rsat D2 k1 R).
Proof.
  intros D D2 [Hd Hr]. apply typ_row_mutind; simpl.
  - split; intros; first [ assumption | exact I | contradiction ].
  - split; intros; first [ assumption | exact I | contradiction ].
  - split; intros; first [ assumption | exact I | contradiction ].
  - split; intros; first [ assumption | exact I | contradiction ].
  - split; intros; first [ assumption | exact I | contradiction ].
  - intros T1 [IH1 _] T2 [_ IH2]. split; [ intros; assumption | ].
    intros w j [Hu Hs']. split; [ intros Hc; exact (IH1 k_Eq (Hu Hc)) | exact (IH2 w (Datatypes.S j) Hs') ].
  - intros R IH. split; [ | intros; contradiction ]. intros k0. destruct k0; simpl;
      first [ (intros _; exact I) | (intros HH; contradiction) | exact (IH _) ].
  - intros a. split; [ | intros; contradiction ]. intros k0 H.
    destruct (Hd a) as [E|E]; [ rewrite E; exact H | rewrite E in H; inversion H; subst; apply finer_any ].
  - intros i. split; intros; first [ assumption | contradiction ].
  - intros B IH. split; [ | intros; contradiction ]. intros k0 Hs'. destruct k0; try exact I; try contradiction.
    exact (proj1 IH k_Eq Hs').
  - intros w A IH. split; [ | intros; contradiction ]. intros k0 Hs'. destruct k0; try exact I; try contradiction.
    exact (proj2 IH w 0 Hs').
  - intros k1 _. exact I.
  - intros r k1 Hs'. destruct (Hr r) as [E|E]; [ rewrite E; exact Hs' | rewrite E in Hs'; simpl in Hs'; inversion Hs'; subst; apply finer_any ].
  - intros l T [IHT _] R IHR k1 [Hs1 Hs2]. split; [ exact (IHT k1 Hs1) | exact (IHR k1 Hs2) ].
  - intros l P _ T [IHT _] R IHR k1 [Hs1 Hs2]. split;
      [ destruct Hs1 as [Hp | Hs1]; [ left; exact Hp | right; exact (IHT k1 Hs1) ]
      | exact (IHR k1 Hs2) ].
Qed.

Lemma sat_mono : forall D D2 k0 T, env_mono D D2 -> sat D k0 T -> sat D2 k0 T.
Proof. intros D D2 k0 T Hm H. exact (proj1 (proj1 (sat_mono_mut D D2 Hm) T) k0 H). Qed.

Lemma rsat_mono : forall D D2 k0 R, env_mono D D2 -> rsat D k0 R -> rsat D2 k0 R.
Proof. intros D D2 k0 R Hm H. exact (proj2 (sat_mono_mut D D2 Hm) R k0 H). Qed.

Lemma rlacksD_mono : forall D D2 l R, env_mono D D2 ->
  rlacksD D l R = true -> rlacksD D2 l R = true.
Proof.
  intros D D2 l R [_ Hr]. induction R as [|r|l' T R IH|l' P T R IH]; simpl; auto.
  - destruct (Hr r) as [E|E]; [ rewrite E; auto | rewrite E; simpl; intros H; discriminate H ].
  - intros H. apply Bool.andb_true_iff in H as [H1 H2]. rewrite H1. apply IH. exact H2.
  - destruct (Nat.eqb l l'); [ | exact IH ].
    intros H. apply Bool.andb_true_iff in H as [H1 H2]. rewrite H1. apply IH. exact H2.
Qed.

Lemma rkok_mono : forall D D2 K R, env_mono D D2 -> rkok D K R -> rkok D2 K R.
Proof.
  intros D D2 K R Hm [H1 H2]. split; [ eapply rsat_mono; eauto | ].
  intros l Hl. eapply rlacksD_mono; [ exact Hm | apply H2; exact Hl ].
Qed.

(* A renamer picks, for a finite set [V] of quantified variables and a finite
   set [B] to avoid, an involution that sends [V] into a list [N] of names
   outside [B] and [V] and fixes everything else.  [P] is a property of the
   names it picks: the [let] renaming below uses [mk_rename], which promises
   nothing, and the completeness proofs ask for even names. *)
Definition renamer (P : atom -> Prop) : Prop :=
  forall (V B : atoms), exists (f : atom -> atom) (N : list atom),
    (forall x, f (f x) = x) /\
    (forall x, In x N -> x `notin` B) /\
    (forall x, In x N -> x `notin` V) /\
    (forall x, x `in` V -> In (f x) N) /\
    (forall x, x `notin` V -> ~ In x N -> f x = x) /\
    (forall x, In x N -> P x).

Lemma mk_rename_renamer : renamer (fun _ => True).
Proof.
  intros V B. destruct (mk_rename V B) as (f & N & H1 & H2 & H3 & H4 & H5).
  exists f, N. repeat split; auto.
Qed.

(* The renaming step shared by every binder that generalizes ([let] and a
   recursive group): rename the quantified variables of [gen G T1 k] to fresh
   names so the substitution cannot capture them (see the story above).  It
   returns the composed substitution under which the bound term is typed, the
   sorts that term is typed under, the substituted scheme, and the facts the
   body needs about it. *)
Lemma tsubst_gen_core_ren : forall (P : atom -> Prop), renamer P ->
  forall G T1 k rk st sr G' A D D' S S',
  supp_ok D S -> supp_ok D' S' -> kres D D' st -> rkres D D' sr ->
  ctx_subst st sr G G' -> tr_supp st sr A -> tr_compat st sr G G' ->
  exists (s' : scheme) (st1 : tsub) (sr1 : rsub) (A1 N Nr : atoms) (k' : sort_fn) (rk' : rkind_fn),
    kres (extr (ext D (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx G)) k)
              (AtomSetImpl.diff (frv_typ T1) (frv_ctx G)) rk)
         (extr (ext D' N k') Nr rk') st1 /\
    rkres (extr (ext D (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx G)) k)
                (AtomSetImpl.diff (frv_typ T1) (frv_ctx G)) rk)
          (extr (ext D' N k') Nr rk') sr1 /\
    ctx_subst st1 sr1 G G' /\ tr_supp st1 sr1 A1 /\ tr_compat st1 sr1 G G' /\
    N [=] AtomSetImpl.diff (ftv_typ (ap_typ st1 sr1 T1)) (ftv_ctx G') /\
    Nr [=] AtomSetImpl.diff (frv_typ (ap_typ st1 sr1 T1)) (frv_ctx G') /\
    supp_ok (extr (ext D' N k') Nr rk') (S' `union` N `union` Nr) /\
    sch_subst st sr (gen G T1 k rk) s' /\
    sch_equiv s' (gen G' (ap_typ st1 sr1 T1) k' rk') /\
    (forall x, tr_compat st sr ((x ~ gen G T1 k rk) ++ G) ((x ~ s') ++ G')) /\
    (forall H H', ctx_subst st sr H H' ->
       ftv_ctx H [<=] ftv_ctx G -> frv_ctx H [<=] frv_ctx G ->
       ctx_subst st1 sr1 H H') /\
    (forall a, a `in` ftv_ctx G -> st1 a = st a) /\
    (forall r, r `in` frv_ctx G -> sr1 r = sr r) /\
    (forall a, a `in` N -> exists b, b `in` AtomSetImpl.diff (ftv_typ T1) (ftv_ctx G) /\ k' a = k b) /\
    (forall a, a `in` N -> P a /\ a `notin` A) /\ (forall r, r `in` Nr -> P r /\ r `notin` A).
Proof.
  intros P Hren G T1 k rk st sr G' A D D' S S' HS HS' Hk Hkr Hcs Hsupp Hcompat.
  destruct Hsupp as [HsuppT [HsuppR HlcS]].
  destruct Hcompat as [HcT [HcFr [HcRt HcRfr]]].
  set (s := gen G T1 k rk).
  set (V := AtomSetImpl.diff (ftv_typ T1) (ftv_ctx G)).
  assert (HsTQ : s_tq s = V) by reflexivity.
  (* [Bav] is the set of names to AVOID: everything mentioned by the
     substitution's support, by either context, or by either environment's
     support.  Anything outside it is fresh. *)
  set (Bav := A `union` ftv_ctx G `union` frv_ctx G `union` ftv_ctx G' `union` frv_ctx G'
              `union` S `union` S').
  destruct (Hren (s_tq s) Bav) as [g [Ng [Hginv [HgNB [HgNV [HgVN [Hgfix HgP]]]]]]].
  destruct (Hren (s_rq s) Bav) as [gr [Ngr [Hgrinv [HgrNB [HgrNV [HgrVN [Hgrfix HgrP]]]]]]].
  assert (HgF : forall a, a `in` amap g (s_tq s) -> a `notin` Bav).
  { intros a Ha. apply amap_in in Ha. destruct Ha as [v [Hv Hgv]]. subst a.
    apply HgNB. apply HgVN. exact Hv. }
  assert (HgrF : forall p, p `in` amap gr (s_rq s) -> p `notin` Bav).
  { intros p Hp. apply amap_in in Hp. destruct Hp as [v [Hv Hgv]]. subst p.
    apply HgrNB. apply HgrVN. exact Hv. }
  assert (Hgfix' : forall C, C [<=] Bav -> (forall x, x `in` C -> x `notin` s_tq s) ->
                   forall c, c `in` C -> g c = c).
  { intros C Hsub Hdisj c Hc. apply Hgfix; [ apply Hdisj; exact Hc |].
    intro HInc. apply (HgNB c HInc). apply Hsub. exact Hc. }
  assert (Hgrfix' : forall C, C [<=] Bav -> (forall x, x `in` C -> x `notin` s_rq s) ->
                    forall c, c `in` C -> gr c = c).
  { intros C Hsub Hdisj c Hc. apply Hgrfix; [ apply Hdisj; exact Hc |].
    intro HInc. apply (HgrNB c HInc). apply Hsub. exact Hc. }
  assert (HQtdisj : forall x, x `in` ftv_ctx G -> x `notin` s_tq s).
  { intros x Hx. unfold s, gen, s_tq; simpl. fsetdec. }
  assert (HQrdisj : forall x, x `in` frv_ctx G -> x `notin` s_rq s).
  { intros x Hx. unfold s, gen, s_rq; simpl. fsetdec. }
  assert (HgfixG : forall c, c `in` ftv_ctx G -> g c = c).
  { apply Hgfix'; [ unfold Bav; fsetdec | exact HQtdisj ]. }
  assert (HgrfixG : forall c, c `in` frv_ctx G -> gr c = c).
  { apply Hgrfix'; [ unfold Bav; fsetdec | exact HQrdisj ]. }
  assert (HsubST : ftv_sch s [<=] ftv_ctx G) by (unfold s; apply ftv_sch_gen_sub).
  assert (HsubSR : frv_sch s [<=] frv_ctx G) by (unfold s; apply frv_sch_gen_sub).
  assert (HgfixS : forall a, a `in` ftv_sch s -> g a = a).
  { apply Hgfix'; [ unfold Bav; fsetdec | intros x Hx; apply HQtdisj; fsetdec ]. }
  assert (HgrfixS : forall r, r `in` frv_sch s -> gr r = r).
  { apply Hgrfix'; [ unfold Bav; fsetdec | intros x Hx; apply HQrdisj; fsetdec ]. }
  assert (HstQ : forall a, a `in` amap g (s_tq s) -> st a = typ_Var a).
  { intros a Ha. apply HsuppT. assert (a `notin` Bav) by (apply HgF; exact Ha).
    unfold Bav in H. fsetdec. }
  assert (HsrQ : forall r, r `in` amap gr (s_rq s) -> sr r = row_Var r).
  { intros r Hr. apply HsuppR. assert (r `notin` Bav) by (apply HgrF; exact Hr).
    unfold Bav in H. fsetdec. }
  assert (Hnc1 : forall a b, b `in` ftv_sch s -> a `in` amap g (s_tq s) -> a `notin` ftv_typ (st b)).
  { intros a b Hb Ha. assert (ftv_typ (st b) [<=] ftv_ctx G') by (apply HcT; fsetdec).
    assert (a `notin` Bav) by (apply HgF; exact Ha). unfold Bav in *. fsetdec. }
  assert (Hnc2 : forall a r, r `in` frv_sch s -> a `in` amap g (s_tq s) -> a `notin` ftv_row (sr r)).
  { intros a r Hr Ha. assert (ftv_row (sr r) [<=] ftv_ctx G') by (apply HcRt; fsetdec).
    assert (a `notin` Bav) by (apply HgF; exact Ha). unfold Bav in *. fsetdec. }
  assert (Hnc3 : forall p b, b `in` ftv_sch s -> p `in` amap gr (s_rq s) -> p `notin` frv_typ (st b)).
  { intros p b Hb Hp. assert (frv_typ (st b) [<=] frv_ctx G') by (apply HcFr; fsetdec).
    assert (p `notin` Bav) by (apply HgrF; exact Hp). unfold Bav in *. fsetdec. }
  assert (Hnc4 : forall p r, r `in` frv_sch s -> p `in` amap gr (s_rq s) -> p `notin` frv_row (sr r)).
  { intros p r Hr Hp. assert (frv_row (sr r) [<=] frv_ctx G') by (apply HcRfr; fsetdec).
    assert (p `notin` Bav) by (apply HgrF; exact Hp). unfold Bav in *. fsetdec. }
  assert (Hcaschinst : sch_subst st sr s (casch st sr g gr s)).
  { intros D1 D1' Hk1 Hkr1 W HW.
    exact (casch_inst st sr g gr s Hginv Hgrinv HgfixS HgrfixS HstQ HsrQ Hnc1 Hnc2 Hnc3 Hnc4 HlcS
             D1 D1' Hk1 Hkr1 W HW). }
  assert (Hbridge : sch_equiv (casch st sr g gr s)
                      (gen G' (ap_typ st sr (ren_typ g gr (s_body s))) (fun a => s_sk s (g a))
                              (fun r => s_rk s (gr r)))).
  { unfold gen. apply casch_gen_sch_equiv.
    - exact Hginv.
    - exact Hgrinv.
    - exact HgfixS.
    - exact HgrfixS.
    - unfold s, gen; simpl. fsetdec.
    - unfold s, gen; simpl. fsetdec.
    - exact HstQ.
    - exact HsrQ.
    - intros a Ha. assert (a `notin` Bav) by (apply HgF; exact Ha). unfold Bav in *. fsetdec.
    - intros r Hr. assert (r `notin` Bav) by (apply HgrF; exact Hr). unfold Bav in *. fsetdec.
    - intros a Ha. apply HcT. fsetdec.
    - intros r Hr. apply HcRt. fsetdec.
    - intros a Ha. apply HcFr. fsetdec.
    - intros r Hr. apply HcRfr. fsetdec. }
  set (A2 := A `union` s_tq s `union` lset Ng `union` s_rq s `union` lset Ngr).
  assert (HbodyT1 : s_body s = T1) by (unfold s, gen; reflexivity).
  set (NS := amap g V).
  set (NR := amap gr (s_rq s)).
  set (k' := fun a => k (g a)).
  set (rk' := fun r => rk (gr r)).
  assert (Hmono : env_mono D' (extr (ext D' NS k') NR rk')).
  { eapply env_mono_trans.
    - apply env_mono_ext_d. intros a Ha.
      assert (HaQ : a `in` amap g (s_tq s)) by (rewrite HsTQ; exact Ha).
      assert (Hb : a `notin` Bav) by (apply HgF; exact HaQ).
      assert (Hn : a `notin` S') by (unfold Bav in Hb; fsetdec). exact (proj1 (HS' a Hn)).
    - apply env_mono_extr_d. intros r Hr. rewrite ext_drk.
      assert (Hb : r `notin` Bav) by (apply HgrF; exact Hr).
      assert (Hn : r `notin` S') by (unfold Bav in Hb; fsetdec). exact (proj2 (HS' r Hn)). }
  assert (Hap1 : ap_typ (fun a : Atom.atom => st (g a)) (fun r : Atom.atom => sr (gr r)) T1
                 = ap_typ st sr (ren_typ g gr T1))
    by apply ap_precomp.
  assert (HEq : NS [=] AtomSetImpl.diff (ftv_typ (ap_typ (fun a : Atom.atom => st (g a)) (fun r : Atom.atom => sr (gr r)) T1))
                                        (ftv_ctx G')).
  { rewrite Hap1. exact (proj1 Hbridge). }
  exists (casch st sr g gr s), (fun a => st (g a)), (fun r => sr (gr r)), A2, NS, NR, k', rk'.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))))))))).
  - (* the bound term's substitution respects the sorts *)
    intros a. rewrite extr_dsort.
    destruct (AtomSetImpl.mem a V) eqn:EV.
    + apply AtomSetFacts.mem_iff in EV.
      assert (HgaNS : g a `in` NS) by (apply amap_in; exists a; auto).
      assert (HgaQ : g a `in` amap g (s_tq s)) by (rewrite HsTQ; exact HgaNS).
      rewrite (ext_in D V k a EV). cbv beta. rewrite (HstQ (g a) HgaQ). cbn [sat].
      rewrite extr_dsort. rewrite (ext_in D' NS k' (g a) HgaNS). unfold k'. rewrite Hginv. apply finer_refl.
    + apply AtomSetFacts.not_mem_iff in EV.
      rewrite (ext_out D V k a EV).
      destruct (List.in_dec Atom.eq_dec a Ng) as [HIn|HNIn].
      * assert (a `notin` S) by (pose proof (HgNB a HIn); unfold Bav in H; fsetdec).
        rewrite (proj1 (HS a H)). apply sat_any.
      * assert (Hga : g a = a) by (apply Hgfix; [ rewrite HsTQ; exact EV | exact HNIn ]).
        cbv beta. rewrite Hga. eapply sat_mono; [ exact Hmono | apply Hk ].
  - (* the bound term's row substitution respects the kinds *)
    intros r. cbv beta.
    destruct (AtomSetImpl.mem r (s_rq s)) eqn:EV.
    + apply AtomSetFacts.mem_iff in EV.
      assert (HgrNR : gr r `in` NR) by (apply amap_in; exists r; auto).
      assert (HgrQ : gr r `in` amap gr (s_rq s)) by exact HgrNR.
      rewrite (extr_in _ _ _ r) by (unfold s, gen in EV; simpl in EV; exact EV).
      rewrite (HsrQ (gr r) HgrQ).
      pose proof (rkok_self (extr (ext D' NS k') NR rk') (gr r)) as Hself.
      rewrite (extr_in (ext D' NS k') NR rk' (gr r) HgrNR) in Hself. unfold rk' in Hself.
      rewrite Hgrinv in Hself. exact Hself.
    + apply AtomSetFacts.not_mem_iff in EV.
      rewrite (extr_out _ _ _ r) by (unfold s, gen in EV; simpl in EV; exact EV).
      rewrite ext_drk.
      destruct (List.in_dec Atom.eq_dec r Ngr) as [HIn|HNIn].
      * assert (r `notin` S) by (pose proof (HgrNB r HIn); unfold Bav in H; fsetdec).
        rewrite (proj2 (HS r H)). apply rkok_any.
      * assert (Hgr : gr r = r) by (apply Hgrfix; [ exact EV | exact HNIn ]).
        rewrite Hgr. eapply rkok_mono; [ exact Hmono | apply Hkr ].
  - (* the bound term is typed under the substitution run after the renaming *)
    apply ctx_subst_precomp; [ exact Hginv | exact Hgrinv | exact Hcs | exact HgfixG | exact HgrfixG ].
  - (* tr_supp *)
    split; [ | split ].
    + intros a Ha. unfold A2 in Ha.
      assert (g a = a).
      { apply Hgfix; [ fsetdec | ]. intro Hc. apply lset_in in Hc. fsetdec. }
      cbv beta. rewrite H. apply HsuppT. fsetdec.
    + intros r Hr. unfold A2 in Hr.
      assert (gr r = r).
      { apply Hgrfix; [ fsetdec | ]. intro Hc. apply lset_in in Hc. fsetdec. }
      cbv beta. rewrite H. apply HsuppR. fsetdec.
    + destruct HlcS as [Hl1 Hl2]. split; intros; [ apply Hl1 | apply Hl2 ].
  - (* tr_compat *)
    unfold tr_compat. repeat split.
    + intros a Ha. cbv beta. rewrite (HgfixG a Ha). apply HcT; exact Ha.
    + intros a Ha. cbv beta. rewrite (HgfixG a Ha). apply HcFr; exact Ha.
    + intros r Hr. cbv beta. rewrite (HgrfixG r Hr). apply HcRt; exact Hr.
    + intros r Hr. cbv beta. rewrite (HgrfixG r Hr). apply HcRfr; exact Hr.
  - exact HEq.
  - rewrite Hap1. exact (proj1 (proj2 Hbridge)).
  - exact (supp_ok_ext2 _ _ _ _ _ _ HS').
  - exact Hcaschinst.
  - (* the substituted scheme is the generalization over the target context *)
    rewrite Hap1. exact Hbridge.
  - (* tr_compat for the context extended with the substituted scheme *)
    intros x. unfold tr_compat; simpl. repeat split.
    + intros a Ha. intros z Hz. apply AtomSetFacts.union_iff. right.
      apply (HcT a); [ fold s; fsetdec | exact Hz ].
    + intros a Ha. intros z Hz. apply AtomSetFacts.union_iff. right.
      apply (HcFr a); [ fold s; fsetdec | exact Hz ].
    + intros r Hr. intros z Hz. apply AtomSetFacts.union_iff. right.
      apply (HcRt r); [ fold s; fsetdec | exact Hz ].
    + intros r Hr. intros z Hz. apply AtomSetFacts.union_iff. right.
      apply (HcRfr r); [ fold s; fsetdec | exact Hz ].
  - (* any context the substitution relates, inside [G], is related under the
       renamed substitution too *)
    intros H H' Hs HHt HHr.
    apply ctx_subst_precomp; [ exact Hginv | exact Hgrinv | exact Hs | | ].
    + intros a Ha. apply HgfixG. apply HHt. exact Ha.
    + intros r Hr. apply HgrfixG. apply HHr. exact Hr.
  - intros a Ha. cbv beta. rewrite (HgfixG a Ha). reflexivity.
  - intros r Hr. cbv beta. rewrite (HgrfixG r Hr). reflexivity.
  - (* a generalized variable of the target has the sort of the one it renames *)
    intros a Ha. apply amap_in in Ha. destruct Ha as [b [Hb Hab]].
    exists b. split; [ exact Hb | ]. subst a. unfold k'. rewrite Hginv. reflexivity.
  - (* the generalized variables are among the names the renamer picked *)
    intros a Ha. apply amap_in in Ha. destruct Ha as [b [Hb Hab]]. subst a.
    assert (Hn : g b `notin` Bav) by (apply HgNB; apply HgVN; exact Hb).
    split; [ apply HgP; apply HgVN; exact Hb | unfold Bav in Hn; fsetdec ].
  - intros r Hr. apply amap_in in Hr. destruct Hr as [b [Hb Hrb]]. subst r.
    assert (Hn : gr b `notin` Bav) by (apply HgrNB; apply HgrVN; exact Hb).
    split; [ apply HgrP; apply HgrVN; exact Hb | unfold Bav in Hn; fsetdec ].
Qed.

Lemma tsubst_gen_core : forall G T1 k rk st sr G' A D D' S S',
  supp_ok D S -> supp_ok D' S' -> kres D D' st -> rkres D D' sr ->
  ctx_subst st sr G G' -> tr_supp st sr A -> tr_compat st sr G G' ->
  exists (s' : scheme) (st1 : tsub) (sr1 : rsub) (A1 N Nr : atoms) (k' : sort_fn) (rk' : rkind_fn),
    kres (extr (ext D (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx G)) k)
              (AtomSetImpl.diff (frv_typ T1) (frv_ctx G)) rk)
         (extr (ext D' N k') Nr rk') st1 /\
    rkres (extr (ext D (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx G)) k)
                (AtomSetImpl.diff (frv_typ T1) (frv_ctx G)) rk)
          (extr (ext D' N k') Nr rk') sr1 /\
    ctx_subst st1 sr1 G G' /\ tr_supp st1 sr1 A1 /\ tr_compat st1 sr1 G G' /\
    N [=] AtomSetImpl.diff (ftv_typ (ap_typ st1 sr1 T1)) (ftv_ctx G') /\
    Nr [=] AtomSetImpl.diff (frv_typ (ap_typ st1 sr1 T1)) (frv_ctx G') /\
    supp_ok (extr (ext D' N k') Nr rk') (S' `union` N `union` Nr) /\
    sch_subst st sr (gen G T1 k rk) s' /\
    sch_equiv s' (gen G' (ap_typ st1 sr1 T1) k' rk') /\
    (forall x, tr_compat st sr ((x ~ gen G T1 k rk) ++ G) ((x ~ s') ++ G')) /\
    (forall H H', ctx_subst st sr H H' ->
       ftv_ctx H [<=] ftv_ctx G -> frv_ctx H [<=] frv_ctx G ->
       ctx_subst st1 sr1 H H') /\
    (forall a, a `in` ftv_ctx G -> st1 a = st a) /\
    (forall r, r `in` frv_ctx G -> sr1 r = sr r) /\
    (forall a, a `in` N -> exists b, b `in` AtomSetImpl.diff (ftv_typ T1) (ftv_ctx G) /\ k' a = k b).
Proof.
  intros G T1 k rk st sr G' A D D' S S' HS HS' Hk Hkr Hcs Hsupp Hcompat.
  destruct (tsubst_gen_core_ren (fun _ => True) mk_rename_renamer G T1 k rk st sr G' A D D' S S'
              HS HS' Hk Hkr Hcs Hsupp Hcompat)
    as (s' & st1 & sr1 & A1 & N & Nr & k' & rk' & H).
  exists s', st1, sr1, A1, N, Nr, k', rk'. tauto.
Qed.

(* [tsubst_gen_core] for a [let] that keeps the variables of [Tm] monomorphic:
   the generalization is over the context extended with a binding of [Tm], and
   the bound term and the body are still typed over [G] alone, so the facts
   about [G] come from [tsubst_gen_core]'s agreement outputs. *)
Lemma tsubst_gen_pin_ren : forall (P : atom -> Prop), renamer P ->
  forall G Tm T1 k rk st sr G' A D D' S S',
  supp_ok D S -> supp_ok D' S' -> kres D D' st -> rkres D D' sr ->
  ctx_subst st sr G G' -> tr_supp st sr A -> tr_compat st sr G G' ->
  exists (s' : scheme) (st1 : tsub) (sr1 : rsub) (A1 N Nr : atoms) (k' : sort_fn) (rk' : rkind_fn),
    kres (extr (ext D (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm G))) k)
              (AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm G))) rk)
         (extr (ext D' N k') Nr rk') st1 /\
    rkres (extr (ext D (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm G))) k)
                (AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm G))) rk)
          (extr (ext D' N k') Nr rk') sr1 /\
    ctx_subst st1 sr1 G G' /\ tr_supp st1 sr1 A1 /\ tr_compat st1 sr1 G G' /\
    N [=] AtomSetImpl.diff (ftv_typ (ap_typ st1 sr1 T1))
                           (ftv_ctx (pin_ctx (ap_typ st sr Tm) G')) /\
    Nr [=] AtomSetImpl.diff (frv_typ (ap_typ st1 sr1 T1))
                            (frv_ctx (pin_ctx (ap_typ st sr Tm) G')) /\
    supp_ok (extr (ext D' N k') Nr rk') (S' `union` N `union` Nr) /\
    sch_subst st sr (gen (pin_ctx Tm G) T1 k rk) s' /\
    sch_equiv s' (gen (pin_ctx (ap_typ st sr Tm) G') (ap_typ st1 sr1 T1) k' rk') /\
    (forall x, tr_compat st sr ((x ~ gen (pin_ctx Tm G) T1 k rk) ++ G) ((x ~ s') ++ G')) /\
    (forall a, a `in` N -> exists b, b `in` AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm G)) /\ k' a = k b) /\
    (forall a, a `in` N -> P a /\ a `notin` A) /\ (forall r, r `in` Nr -> P r /\ r `notin` A).
Proof.
  intros P Hren G Tm T1 k rk st sr G' A D D' S S' HS HS' Hk Hkr Hcs Hsupp Hcompat.
  pose proof (ctx_subst_cons st sr pin_name (sch_mono Tm) (sch_mono (ap_typ st sr Tm)) G G'
                (sch_subst_mono st sr Tm) Hcs) as Hcsp.
  pose proof (tr_compat_cons_mono st sr G G' pin_name Tm Hcompat) as Hcp.
  destruct (tsubst_gen_core_ren P Hren (pin_ctx Tm G) T1 k rk st sr (pin_ctx (ap_typ st sr Tm) G') A D D' S S'
              HS HS' Hk Hkr Hcsp Hsupp Hcp)
    as [s' [st1 [sr1 [A1 [N [Nr [k' [rk' [Hk1 [Hkr1 [Hcs1 [Hsupp1 [Hcompat1 [HN [HNr [HS1 [Hsi [Hbr [Hcx [Hctx [Hagt [Hagr [Hlk HPP]]]]]]]]]]]]]]]]]]]]]]].
  assert (HGp : ftv_ctx G [<=] ftv_ctx (pin_ctx Tm G)) by (rewrite ftv_pin_ctx; fsetdec).
  assert (HGpr : frv_ctx G [<=] frv_ctx (pin_ctx Tm G)) by (rewrite frv_pin_ctx; fsetdec).
  exists s', st1, sr1, A1, N, Nr, k', rk'.
  refine (conj Hk1 (conj Hkr1 (conj (Hctx G G' Hcs HGp HGpr) (conj Hsupp1 (conj _ (conj HN (conj HNr (conj HS1
            (conj Hsi (conj Hbr (conj _ (conj Hlk HPP)))))))))))).
  - destruct Hcompat as [c1 [c2 [c3 c4]]].
    refine (conj _ (conj _ (conj _ _))).
    + intros a Ha. rewrite (Hagt a (HGp a Ha)). apply c1. exact Ha.
    + intros a Ha. rewrite (Hagt a (HGp a Ha)). apply c2. exact Ha.
    + intros r Hr. rewrite (Hagr r (HGpr r Hr)). apply c3. exact Hr.
    + intros r Hr. rewrite (Hagr r (HGpr r Hr)). apply c4. exact Hr.
  - intros x.
    destruct Hcompat as [c1 [c2 [c3 c4]]].
    destruct (Hcp) as [d1 [d2 [d3 d4]]].
    pose proof (ftv_sch_gen_sub (pin_ctx Tm G) T1 k rk) as Hsubt.
    pose proof (frv_sch_gen_sub (pin_ctx Tm G) T1 k rk) as Hsubr.
    set (T1' := ap_typ st1 sr1 T1).
    assert (Hs't : forall z, z `in` ftv_typ T1' -> z `in` ftv_ctx (pin_ctx (ap_typ st sr Tm) G') ->
                     z `in` ftv_sch s').
    { intros z Hz1 Hz2. apply (proj2 (Ftv_sch_equiv _ _ z Hbr)).
      unfold Ftv_sch, ftv_sch, gen; simpl. apply AtomSetFacts.diff_iff. split; [ exact Hz1 | ].
      intro Hq. apply AtomSetFacts.diff_iff in Hq. tauto. }
    assert (Hs'r : forall z, z `in` frv_typ T1' -> z `in` frv_ctx (pin_ctx (ap_typ st sr Tm) G') ->
                     z `in` frv_sch s').
    { intros z Hz1 Hz2. apply (proj2 (Frv_sch_equiv _ _ z Hbr)).
      unfold Frv_sch, frv_sch, gen; simpl. apply AtomSetFacts.diff_iff. split; [ exact Hz1 | ].
      intro Hq. apply AtomSetFacts.diff_iff in Hq. tauto. }
    unfold tr_compat; simpl. repeat split.
    + intros a Ha z Hz. apply AtomSetFacts.union_iff in Ha. destruct Ha as [Ha|Ha].
      * assert (HaT1 : a `in` ftv_typ T1)
          by (unfold ftv_sch, gen in Ha; simpl in Ha; apply AtomSetFacts.diff_iff in Ha; tauto).
        apply AtomSetFacts.union_iff. left. apply Hs't.
        -- unfold T1'. apply (ftv_ap_in1 st1 sr1 T1 z a HaT1). rewrite (Hagt a (Hsubt a Ha)). exact Hz.
        -- apply (d1 a (Hsubt a Ha) z Hz).
      * apply AtomSetFacts.union_iff. right. apply (c1 a Ha z Hz).
    + intros a Ha z Hz. apply AtomSetFacts.union_iff in Ha. destruct Ha as [Ha|Ha].
      * assert (HaT1 : a `in` ftv_typ T1)
          by (unfold ftv_sch, gen in Ha; simpl in Ha; apply AtomSetFacts.diff_iff in Ha; tauto).
        apply AtomSetFacts.union_iff. left. apply Hs'r.
        -- unfold T1'. apply (frv_ap_in1 st1 sr1 T1 z a HaT1). rewrite (Hagt a (Hsubt a Ha)). exact Hz.
        -- apply (d2 a (Hsubt a Ha) z Hz).
      * apply AtomSetFacts.union_iff. right. apply (c2 a Ha z Hz).
    + intros r Hr z Hz. apply AtomSetFacts.union_iff in Hr. destruct Hr as [Hr|Hr].
      * assert (HrT1 : r `in` frv_typ T1)
          by (unfold frv_sch, gen in Hr; simpl in Hr; apply AtomSetFacts.diff_iff in Hr; tauto).
        apply AtomSetFacts.union_iff. left. apply Hs't.
        -- unfold T1'. apply (ftv_ap_in2 st1 sr1 T1 z r HrT1). rewrite (Hagr r (Hsubr r Hr)). exact Hz.
        -- apply (d3 r (Hsubr r Hr) z Hz).
      * apply AtomSetFacts.union_iff. right. apply (c3 r Hr z Hz).
    + intros r Hr z Hz. apply AtomSetFacts.union_iff in Hr. destruct Hr as [Hr|Hr].
      * assert (HrT1 : r `in` frv_typ T1)
          by (unfold frv_sch, gen in Hr; simpl in Hr; apply AtomSetFacts.diff_iff in Hr; tauto).
        apply AtomSetFacts.union_iff. left. apply Hs'r.
        -- unfold T1'. apply (frv_ap_in2 st1 sr1 T1 z r HrT1). rewrite (Hagr r (Hsubr r Hr)). exact Hz.
        -- apply (d4 r (Hsubr r Hr) z Hz).
      * apply AtomSetFacts.union_iff. right. apply (c4 r Hr z Hz).
Qed.

Lemma tsubst_gen_pin : forall G Tm T1 k rk st sr G' A D D' S S',
  supp_ok D S -> supp_ok D' S' -> kres D D' st -> rkres D D' sr ->
  ctx_subst st sr G G' -> tr_supp st sr A -> tr_compat st sr G G' ->
  exists (s' : scheme) (st1 : tsub) (sr1 : rsub) (A1 N Nr : atoms) (k' : sort_fn) (rk' : rkind_fn),
    kres (extr (ext D (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm G))) k)
              (AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm G))) rk)
         (extr (ext D' N k') Nr rk') st1 /\
    rkres (extr (ext D (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm G))) k)
                (AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm G))) rk)
          (extr (ext D' N k') Nr rk') sr1 /\
    ctx_subst st1 sr1 G G' /\ tr_supp st1 sr1 A1 /\ tr_compat st1 sr1 G G' /\
    N [=] AtomSetImpl.diff (ftv_typ (ap_typ st1 sr1 T1))
                           (ftv_ctx (pin_ctx (ap_typ st sr Tm) G')) /\
    Nr [=] AtomSetImpl.diff (frv_typ (ap_typ st1 sr1 T1))
                            (frv_ctx (pin_ctx (ap_typ st sr Tm) G')) /\
    supp_ok (extr (ext D' N k') Nr rk') (S' `union` N `union` Nr) /\
    sch_subst st sr (gen (pin_ctx Tm G) T1 k rk) s' /\
    sch_equiv s' (gen (pin_ctx (ap_typ st sr Tm) G') (ap_typ st1 sr1 T1) k' rk') /\
    (forall x, tr_compat st sr ((x ~ gen (pin_ctx Tm G) T1 k rk) ++ G) ((x ~ s') ++ G')) /\
    (forall a, a `in` N -> exists b, b `in` AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm G)) /\ k' a = k b).
Proof.
  intros G Tm T1 k rk st sr G' A D D' S S' HS HS' Hk Hkr Hcs Hsupp Hcompat.
  destruct (tsubst_gen_pin_ren (fun _ => True) mk_rename_renamer G Tm T1 k rk st sr G' A D D' S S'
              HS HS' Hk Hkr Hcs Hsupp Hcompat)
    as (s' & st1 & sr1 & A1 & N & Nr & k' & rk' & H).
  exists s', st1, sr1, A1, N, Nr, k', rk'. tauto.
Qed.

(* The general type/row substitution lemma: a kind-respecting substitution
   applied to a derivation, with the context substituted capture-avoidingly
   ([ctx_subst]), finite support ([tr_supp]) and image-compatibility
   ([tr_compat]).  Every case is structural except T-Let, which freshens the
   let-generalized variables (via [mk_rename]) so that [casch_inst] supplies the
   instances and [casch_gen_sch_equiv] lines the scheme back up with [gen].

   What it says, in everyday terms: take any typing derivation, and a
   substitution [st]/[sr] ([st] replaces type variables, [sr] replaces row
   variables).  If the new context [G'] is what you get from [G] by applying
   the substitution (that is [ctx_subst]), and the substitution only changes
   a bounded set [A] of names ([tr_supp]) and does not smuggle in names that
   [G'] lacks ([tr_compat]), then the same term still type checks, at the
   substituted type.  [G'] may have extra variables; that slack is what lets
   the identity substitution double as WEAKENING (adding unused variables).

   The kinding environments [D] (source) and [D'] (target) enter in two
   places: the substitution must respect sorts ([kres D D' st]), and each
   environment is [Any] outside a finite set ([supp_ok]), which is what lets
   the fresh names a [let] is renamed onto carry any sort the original names
   had.

   How the proof goes: we prove it for every typing derivation by taking each
   typing rule in turn.  When the rule has sub-derivations, we may assume the
   lemma already holds for them: that assumption is the induction hypothesis,
   named [IH], [IH1], [IH2] below. *)
Lemma typing_tsubst_gen_mut :
  (forall D G e T, typing D G e T -> forall st sr G' D' A S S',
      uniq G' -> supp_ok D S -> supp_ok D' S' -> kres D D' st -> rkres D D' sr ->
      ctx_subst st sr G G' -> tr_supp st sr A -> tr_compat st sr G G' ->
      typing D' G' e (ap_typ st sr T)) /\
  (forall D G fs R, field_typing D G fs R -> forall st sr G' D' A S S',
      uniq G' -> supp_ok D S -> supp_ok D' S' -> kres D D' st -> rkres D D' sr ->
      ctx_subst st sr G G' -> tr_supp st sr A -> tr_compat st sr G G' ->
      field_typing D' G' fs (ap_row st sr R)).
Proof.
  apply typing_field_mutind.
  - (* T_Var: the scheme in [G] has a matching scheme in [G'], and any instance
       of the first becomes an instance of the second. *)
    intros D G x s T Hu Hb Hi st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat.
    destruct (ctx_subst_binds _ _ _ _ _ _ Hcs Hb) as [s' [Hb' Hss]].
    apply T_Var with (s := s'); auto. apply (Hss D D' Hk Hkr). exact Hi.
  - intros D G n T Hu Hs st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat.
    apply T_Num; auto. eapply sat_ap; eauto.
  - intros D G d Hu st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. apply T_Dec; auto.
  - intros D G Hu st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. apply T_True; auto.
  - intros D G Hu st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. apply T_False; auto.
  - (* T_Abs: the body is typed with the parameter added at [T1]. *)
    intros L D G e T1 T2 Ht IH st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl.
    apply T_Abs with (L := L `union` dom G'). intros x Hx.
    apply (IH x ltac:(fsetdec) st sr ((x ~ sch_mono (ap_typ st sr T1)) ++ G') D' A S S').
    + constructor; [ assumption | fsetdec ].
    + assumption.
    + assumption.
    + assumption.
    + assumption.
    + apply ctx_subst_cons; [ apply sch_subst_mono | assumption ].
    + assumption.
    + apply tr_compat_cons_mono; assumption.
  - (* T_App: nothing is bound. *)
    intros D G e1 e2 T1 T2 Ht1 IH1 Ht2 IH2 st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat.
    simpl in *. eapply T_App; [ eapply IH1 | eapply IH2 ]; eauto.
  - (* T_Let: the renaming of the generalized variables is [tsubst_gen_core];
       here we rebuild the [let] around it. *)
    intros L0 D G e1 e2 T1 T2 k rk Tm Hgv Hlp Ht1 IH1 Ht2 IH2 st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat.
    destruct (tsubst_gen_pin G Tm T1 k rk st sr G' A D D' S S' HS HS' Hk Hkr Hcs Hsupp Hcompat)
      as [s' [st1 [sr1 [A1 [N [Nr [k' [rk' [Hk1 [Hkr1 [Hcs1 [Hsupp1 [Hcompat1 [HN [HNr [HS1 [Hsi [Hbr [Hcx Hlk]]]]]]]]]]]]]]]]]]].
    apply T_Let with (L := L0 `union` dom G') (T1 := ap_typ st1 sr1 T1) (k := k') (rk := rk')
      (Tm := ap_typ st sr Tm);
      [ assumption | | | ].
    + intros Hc a Ha. apply (proj2 (HN a)) in Ha.
      destruct (Hlk a Ha) as [b [Hb Hkb]]. rewrite Hkb. apply Hlp; assumption.
    + eapply typing_pw.
      * apply (IH1 st1 sr1 G' (extr (ext D' N k') Nr rk') A1
                 (S `union` AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm G))
                    `union` AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm G)))
                 (S' `union` N `union` Nr)
                 Hu' (supp_ok_ext2 _ _ _ _ _ _ HS) HS1 Hk1 Hkr1 Hcs1 Hsupp1 Hcompat1).
      * apply denv_eq_trans with (D2 := extr (ext D' (AtomSetImpl.diff (ftv_typ (ap_typ st1 sr1 T1))
                                         (ftv_ctx (pin_ctx (ap_typ st sr Tm) G'))) k') Nr rk').
        -- apply extr_pw. apply ext_set_eq_d. exact HN.
        -- apply extr_set_eq. exact HNr.
    + intros x Hx.
      apply typing_sch_equiv_ctx with (G := (x ~ s') ++ G').
      * apply (IH2 x ltac:(fsetdec) st sr ((x ~ s') ++ G') D' A S S').
        -- constructor; [ assumption | fsetdec ].
        -- assumption.
        -- assumption.
        -- assumption.
        -- assumption.
        -- apply ctx_subst_cons; [ exact Hsi | exact Hcs ].
        -- exact Hsupp.
        -- apply Hcx.
      * apply ctx_equiv_cons; [ exact Hbr | apply ctx_equiv_refl ].
  - (* T_LetMono: the binding is monomorphic, so it is the function case. *)
    intros L0 D G e1 e2 T1 T2 Ht1 IH1 Ht2 IH2 st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat.
    apply T_LetMono with (L := L0 `union` dom G') (T1 := ap_typ st sr T1);
      [ eapply IH1; eauto | ].
    intros x Hx.
    apply (IH2 x ltac:(fsetdec) st sr ((x ~ sch_mono (ap_typ st sr T1)) ++ G') D' A S S').
    + constructor; [ assumption | fsetdec ].
    + assumption.
    + assumption.
    + assumption.
    + assumption.
    + apply ctx_subst_cons; [ apply sch_subst_mono | assumption ].
    + assumption.
    + apply tr_compat_cons_mono; assumption.
  - (* T_Letrec: the members are typed with the group's record type [R]
       monomorphic, and the body with the group generalized like a [let]. *)
    intros L0 D G fs e2 R T k rk Hfg Hfs IHfs Ht2 IH2 st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat.
    destruct (tsubst_gen_core G (typ_Record R) k rk st sr G' A D D' S S' HS HS' Hk Hkr Hcs Hsupp Hcompat)
      as [s' [st1 [sr1 [A1 [N [Nr [k' [rk' [Hk1 [Hkr1 [Hcs1 [Hsupp1 [Hcompat1 [HN [HNr [HS1 [Hsi [Hbr [Hcx _]]]]]]]]]]]]]]]]]]].
    apply T_Letrec with (L := L0 `union` dom G') (R := ap_row st1 sr1 R) (k := k') (rk := rk');
      [ assumption | | ].
    + intros p Hp.
      eapply field_typing_pw.
      * apply (IHfs p ltac:(fsetdec) st1 sr1
                 ((p ~ sch_mono (ap_typ st1 sr1 (typ_Record R))) ++ G') (extr (ext D' N k') Nr rk') A1
                 (S `union` AtomSetImpl.diff (ftv_typ (typ_Record R)) (ftv_ctx G)
                    `union` AtomSetImpl.diff (frv_typ (typ_Record R)) (frv_ctx G))
                 (S' `union` N `union` Nr)).
        -- constructor; [ assumption | fsetdec ].
        -- apply supp_ok_ext2. exact HS.
        -- exact HS1.
        -- exact Hk1.
        -- exact Hkr1.
        -- apply ctx_subst_cons; [ apply sch_subst_mono | assumption ].
        -- assumption.
        -- apply tr_compat_cons_mono; assumption.
      * apply denv_eq_trans with (D2 := extr (ext D' (AtomSetImpl.diff (ftv_typ (ap_typ st1 sr1 (typ_Record R)))
                                         (ftv_ctx G')) k') Nr rk').
        -- apply extr_pw. apply ext_set_eq_d. exact HN.
        -- apply extr_set_eq. exact HNr.
    + intros p Hp.
      apply typing_sch_equiv_ctx with (G := (p ~ s') ++ G').
      * apply (IH2 p ltac:(fsetdec) st sr ((p ~ s') ++ G') D' A S S').
        -- constructor; [ assumption | fsetdec ].
        -- assumption.
        -- assumption.
        -- assumption.
        -- assumption.
        -- apply ctx_subst_cons; [ exact Hsi | exact Hcs ].
        -- exact Hsupp.
        -- apply Hcx.
      * apply ctx_equiv_cons; [ exact Hbr | apply ctx_equiv_refl ].
  - (* T_Record *) intros D G fs R Ht IH Hnm Hd st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl.
    apply T_Record; [ eapply IH; eauto | exact Hnm | exact Hd ].
  - (* T_Obj: the receiver row, the literal's row and every method's type are substituted alike *)
    intros D G fs R Rt Ht IH Hms Hd st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl.
    pose proof (proj2 (proj2 Hsupp)) as Hl.
    apply T_Obj with (Rt := ap_row st sr Rt); [ eapply IH; eauto | | exact Hd ].
    rewrite <- (ap_row_tail_with st sr R Rt (field_typing_plain_spine _ _ _ _ Ht)).
    apply meths_shared_ap; assumption.
  - (* T_Proj *) intros D G e l T R Ht IH st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat.
    eapply T_Proj. simpl in IH. eapply IH; eauto.
  - (* T_Conv *) intros D G e T T' Ht IH Hte st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat.
    eapply T_ConvD; [ eapply IH; eauto | eapply teqD_ap; eauto ].
  - (* T_Unit *) intros D G Hu st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl. apply T_Unit; auto.
  - (* T_Str *) intros D G q Hu st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl. apply T_Str; auto.
  - (* T_If *)
    intros D G e1 e2 e3 T Ht1 IH1 Ht2 IH2 Ht3 IH3 st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat.
    simpl in *. eapply T_If; [ eapply IH1 | eapply IH2 | eapply IH3 ]; eauto.
  - (* T_ToFloat: the operand's sort carries over; [Float] is closed. *)
    intros D G e A0 Ht IH Hs st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl.
    eapply T_ToFloat; [ eapply IH; eauto | eapply sat_ap; eauto ].
  - (* T_Bin: the signature is stable under a kind-respecting substitution. *)
    intros D G e1 o e2 A0 B0 R0 Ht1 IH1 Ht2 IH2 Hs st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat.
    eapply T_Bin; [ eapply IH1; eauto | eapply IH2; eauto | eapply bin_sig_ap; eauto ].
  - (* T_Spread: the entry's types are substituted, its label is not. *)
    intros D G e1 l e2 P T R Ht1 IH1 Ht2 IH2 st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl.
    eapply T_Spread; [ eapply IH1; eauto | eapply IH2; eauto ].
  - (* T_SpreadL: a row that lacks the label by its kind still lacks it after a
       substitution that respects the kinds. *)
    intros D G e1 l e2 T R Ht1 IH1 Hl Ht2 IH2 st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl.
    eapply T_SpreadL; [ eapply IH1; eauto | eapply rlacksD_ap; eassumption | eapply IH2; eauto ].
  - (* T_Restrict: [rm] is stable under substitution. *)
    intros D G e l R0 T R Ht IH Hrm st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl.
    eapply T_Restrict; [ eapply IH; eauto | eapply rm_ap; eauto ].
  - (* T_Fold: the substitution commutes with unrolling because its images are closed *)
    intros D G e B Hlc Hg Ht IH st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl.
    pose proof (proj2 (proj2 Hsupp)) as Hl.
    apply T_Fold; [ apply ap_lc; assumption | apply guarded_ap; assumption | ].
    pose proof (ap_open st sr B 0 (typ_Mu B) Hl) as E. simpl in E. rewrite <- E.
    eapply IH; eauto.
  - (* T_Unfold *)
    intros D G e B Hlc Hg Ht IH st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat.
    pose proof (proj2 (proj2 Hsupp)) as Hl.
    rewrite (ap_open st sr B 0 (typ_Mu B) Hl).
    apply T_Unfold; [ apply ap_lc; assumption | apply guarded_ap; assumption | ].
    eapply IH; eauto.
  - (* T_Con: the payload type depends on the parameters alone, and a
       substitution acts on the parameters. *)
    intros D G w tg e Ts Hlt Ht IH st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl.
    rewrite ap_spine. apply T_Con; [ exact Hlt | ].
    rewrite <- ap_tag_payload. eapply IH; eauto.
  - (* T_Match: the arms bind the payload at its substituted type, as a
       function binds its parameter. *)
    intros L D G w Ts e ars T Ht IHe Hwf Harm IHarm Hdef IHdef
      st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat.
    apply T_Match with (L := L `union` dom G') (w := w) (Ts := map (ap_typ st sr) Ts).
    + rewrite <- ap_spine.
      change (typing D' G' e (ap_typ st sr (typ_Grp w (spine Ts)))).
      eapply IHe; eauto.
    + exact Hwf.
    + intros tg b Hf x Hx. rewrite <- ap_tag_payload.
      apply (IHarm tg b Hf x ltac:(fsetdec) st sr
               ((x ~ sch_mono (ap_typ st sr (tag_payload w Ts tg))) ++ G') D' A S S').
      * constructor; [ assumption | fsetdec ].
      * assumption.
      * assumption.
      * assumption.
      * assumption.
      * apply ctx_subst_cons; [ apply sch_subst_mono | assumption ].
      * assumption.
      * apply tr_compat_cons_mono; assumption.
    + intros e0 Hd. eapply IHdef; eauto.
  - intros D G Hu st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl. apply FT_nil; auto.
  - intros D G l e T fs R Ht1 IH1 Ht2 IH2 st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl.
    eapply FT_cons; [ eapply IH1 | eapply IH2 ]; eauto.
  - intros D G l e T fs R Ht1 IH1 Ht2 IH2 st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl.
    eapply FT_meth; [ eapply IH1 | eapply IH2 ]; eauto.
Qed.

Lemma kres_id : forall D, kres D D idt.
Proof. intros D a. unfold idt. simpl. apply finer_refl. Qed.

Lemma rkres_id : forall D, rkres D D idr.
Proof. intros D r. unfold idr. apply rkok_self. Qed.

(* L4 (weakening): inserting a middle block preserves typing -- the identity
   substitution into a larger context, via the general lemma.

   What it says: if a term is well typed in a context, it is still well typed
   when we add more (unrelated) variables to the context.  Extra information
   in the table can never make a term ill typed. *)
Lemma typing_weaken : forall D S E F G e T,
  supp_ok D S ->
  typing D (E ++ G) e T ->
  uniq (E ++ F ++ G) ->
  typing D (E ++ F ++ G) e T.
Proof.
  intros D S E F G e T HS Hty Hu.
  assert (Heq : ap_typ idt idr T = T) by (apply ap_typ_pointwise_id; reflexivity).
  rewrite <- Heq.
  apply (proj1 typing_tsubst_gen_mut D (E ++ G) e T Hty idt idr (E ++ F ++ G) D {} S S).
  - exact Hu.
  - exact HS.
  - exact HS.
  - apply kres_id.
  - apply rkres_id.
  - apply ctx_subst_weaken. intros x s Hb. apply binds_weaken; exact Hb.
  - split; [ intros a Ha; reflexivity | split; [ intros r Hr; reflexivity | apply lc_sub_id ] ].
  - unfold tr_compat. repeat split; intros a Ha.
    + unfold idt; simpl.
      assert (a `in` ftv_ctx (E ++ F ++ G)).
      { rewrite !ftv_ctx_app. rewrite ftv_ctx_app in Ha. fsetdec. }
      fsetdec.
    + unfold idt; simpl. fsetdec.
    + unfold idr; simpl. fsetdec.
    + unfold idr; simpl.
      assert (a `in` frv_ctx (E ++ F ++ G)).
      { rewrite !frv_ctx_app. rewrite frv_ctx_app in Ha. fsetdec. }
      fsetdec.
Qed.

(* A derivation moves between two kinding environments that agree on the
   variables the context and the type mention.  Any other variable the
   derivation uses internally is replaced by [Float] (a type variable) or by the
   empty row (a row variable): [Float] satisfies every sort and the empty row
   every kind.  Only variables in the finite support of the source environment
   can carry a constraint, so only those need replacing. *)
Lemma typing_denv_agree : forall D0 D Sd0 Sd ST SR G e T,
  typing D0 G e T -> supp_ok D0 Sd0 -> supp_ok D Sd ->
  ftv_ctx G [<=] ST -> ftv_typ T [<=] ST ->
  frv_ctx G [<=] SR -> frv_typ T [<=] SR ->
  (forall a, a `in` ST -> D a = D0 a) ->
  (forall r, r `in` SR -> drk D r = drk D0 r) ->
  typing D G e T.
Proof.
  intros D0 D Sd0 Sd ST SR G e T Hty HS0 HS HG HT HGr HTr Hag Hagr.
  set (A := AtomSetImpl.diff Sd0 ST).
  set (AR := AtomSetImpl.diff Sd0 SR).
  set (st := fun a : typvar => if AtomSetImpl.mem a A then typ_Float else typ_Var a).
  set (sr := fun r : rowvar => if AtomSetImpl.mem r AR then row_Empty else row_Var r).
  assert (Hst : forall a, a `in` ST -> st a = typ_Var a).
  { intros a Ha. unfold st. destruct (AtomSetImpl.mem a A) eqn:Em; [ | reflexivity ].
    apply AtomSetFacts.mem_iff in Em. unfold A in Em. apply AtomSetFacts.diff_iff in Em. tauto. }
  assert (Hsr : forall r, r `in` SR -> sr r = row_Var r).
  { intros r Hr. unfold sr. destruct (AtomSetImpl.mem r AR) eqn:Em; [ | reflexivity ].
    apply AtomSetFacts.mem_iff in Em. unfold AR in Em. apply AtomSetFacts.diff_iff in Em. tauto. }
  assert (Heq : ap_typ st sr T = T).
  { apply ap_typ_fix.
    - intros a Ha. apply Hst. apply HT. exact Ha.
    - intros r Hr. apply Hsr. apply HTr. exact Hr. }
  assert (Hlcst : lc_sub st sr).
  { split.
    - intros a. unfold st. destruct (AtomSetImpl.mem a A); exact I.
    - intros r. unfold sr. destruct (AtomSetImpl.mem r AR); exact I. }
  rewrite <- Heq.
  apply (proj1 typing_tsubst_gen_mut D0 G e T Hty st sr G D (A `union` AR) Sd0 Sd).
  - eapply typing_uniq; exact Hty.
  - exact HS0.
  - exact HS.
  - intros a. unfold st. destruct (AtomSetImpl.mem a A) eqn:Em.
    + simpl. exact I.
    + apply AtomSetFacts.not_mem_iff in Em. simpl.
      destruct (AtomSetImpl.mem a ST) eqn:Em2.
      * apply AtomSetFacts.mem_iff in Em2. rewrite (Hag a Em2). apply finer_refl.
      * assert (Hnot : a `notin` Sd0).
        { intro Hc. apply Em. unfold A. apply AtomSetFacts.diff_iff. split; [ exact Hc | ].
          apply AtomSetFacts.not_mem_iff in Em2. exact Em2. }
        rewrite (proj1 (HS0 a Hnot)). apply finer_any.
  - intros r. unfold sr. destruct (AtomSetImpl.mem r AR) eqn:Em.
    + split; [ simpl; exact I | intros l _; reflexivity ].
    + apply AtomSetFacts.not_mem_iff in Em.
      destruct (AtomSetImpl.mem r SR) eqn:Em2.
      * apply AtomSetFacts.mem_iff in Em2. rewrite <- (Hagr r Em2). apply rkok_self.
      * assert (Hnot : r `notin` Sd0).
        { intro Hc. apply Em. unfold AR. apply AtomSetFacts.diff_iff. split; [ exact Hc | ].
          apply AtomSetFacts.not_mem_iff in Em2. exact Em2. }
        rewrite (proj2 (HS0 r Hnot)). apply rkok_any.
  - apply ctx_subst_fix; [ | | exact Hlcst ].
    + intros a Ha. apply Hst. apply HG. exact Ha.
    + intros r Hr. apply Hsr. apply HGr. exact Hr.
  - split; [ | split ].
    + intros a Ha. unfold st. destruct (AtomSetImpl.mem a A) eqn:Em; [ | reflexivity ].
      apply AtomSetFacts.mem_iff in Em. exfalso. apply Ha. fsetdec.
    + intros r Hr. unfold sr. destruct (AtomSetImpl.mem r AR) eqn:Em; [ | reflexivity ].
      apply AtomSetFacts.mem_iff in Em. exfalso. apply Hr. fsetdec.
    + exact Hlcst.
  - unfold tr_compat. repeat split; intros a Ha.
    + rewrite (Hst a (HG a Ha)). simpl. fsetdec.
    + rewrite (Hst a (HG a Ha)). simpl. fsetdec.
    + rewrite (Hsr a (HGr a Ha)). simpl. fsetdec.
    + rewrite (Hsr a (HGr a Ha)). simpl. fsetdec.
Qed.

(* Every variable is [Any] in [d_any], so a substitution that fixes the
   context's variables and has finite support preserves typing there. *)
Lemma typing_tsubst_fix : forall G e T st sr A,
  typing d_any G e T -> tr_supp st sr A ->
  (forall a, a `in` ftv_ctx G -> st a = typ_Var a) ->
  (forall r, r `in` frv_ctx G -> sr r = row_Var r) ->
  typing d_any G e (ap_typ st sr T).
Proof.
  intros G e T st sr A Hty Hsupp Hfa Hfr.
  apply (proj1 typing_tsubst_gen_mut d_any G e T Hty st sr G d_any A {} {}).
  - eapply typing_uniq; exact Hty.
  - intros a _. split; reflexivity.
  - intros a _. split; reflexivity.
  - intros a. apply sat_any.
  - intros r. apply rkok_any.
  - apply ctx_subst_fix; [ assumption | assumption | exact (proj2 (proj2 Hsupp)) ].
  - exact Hsupp.
  - unfold tr_compat. repeat split.
    + intros a Ha. rewrite (Hfa a Ha). simpl. fsetdec.
    + intros a Ha. rewrite (Hfa a Ha). simpl. fsetdec.
    + intros r Hr. rewrite (Hfr r Hr). simpl. fsetdec.
    + intros r Hr. rewrite (Hfr r Hr). simpl. fsetdec.
Qed.

(* A value typed at the body of a generalization has every instance of the
   generalization.  The bound term is typed under the environment extended
   with the sorts and kinds the scheme records; the instance is typed in an
   environment that agrees with the ambient one on the context. *)
Lemma typing_inst_gen : forall D0 D Sd0 Sd G P v T1 k rk W,
  ftv_ctx G [<=] ftv_ctx P -> frv_ctx G [<=] frv_ctx P ->
  typing (extr (ext D0 (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx P)) k)
               (AtomSetImpl.diff (frv_typ T1) (frv_ctx P)) rk) G v T1 ->
  inst D W (gen P T1 k rk) ->
  supp_ok D0 Sd0 -> supp_ok D Sd ->
  (forall a, a `in` ftv_ctx G `union` ftv_sch (gen P T1 k rk) -> D a = D0 a) ->
  (forall r, r `in` frv_ctx G `union` frv_sch (gen P T1 k rk) -> drk D r = drk D0 r) ->
  typing D G v W.
Proof.
  intros D0 D Sd0 Sd G P v T1 k rk W HGP HGPr Hv [st [sr [Hst [Hsr [HW [Hsat [Hrks Hlcs]]]]]]] HS0 HS Hag Hagr.
  cbn [gen s_tq s_rq s_body s_sk s_rk] in Hst, Hsr, HW, Hsat, Hrks.
  set (V := AtomSetImpl.diff (ftv_typ T1) (ftv_ctx P)) in *.
  set (Vr := AtomSetImpl.diff (frv_typ T1) (frv_ctx P)) in *.
  set (A := AtomSetImpl.diff Sd0 (ftv_ctx G `union` ftv_sch (gen P T1 k rk))).
  set (AR := AtomSetImpl.diff Sd0 (frv_ctx G `union` frv_sch (gen P T1 k rk))).
  set (st' := fun a : typvar =>
        if AtomSetImpl.mem a V then st a
        else if AtomSetImpl.mem a A then typ_Float else typ_Var a).
  set (sr' := fun r : rowvar =>
        if AtomSetImpl.mem r Vr then sr r
        else if AtomSetImpl.mem r AR then row_Empty else row_Var r).
  assert (Hst'G : forall a, a `in` ftv_ctx G -> st' a = typ_Var a).
  { intros a Ha. unfold st'.
    destruct (AtomSetImpl.mem a V) eqn:E1.
    - apply AtomSetFacts.mem_iff in E1. unfold V in E1. apply AtomSetFacts.diff_iff in E1.
      exfalso. apply (proj2 E1). apply HGP. exact Ha.
    - destruct (AtomSetImpl.mem a A) eqn:E2; [ | reflexivity ].
      apply AtomSetFacts.mem_iff in E2. unfold A in E2. apply AtomSetFacts.diff_iff in E2.
      exfalso. apply (proj2 E2). apply AtomSetFacts.union_iff. left. exact Ha. }
  assert (Hsr'G : forall r, r `in` frv_ctx G -> sr' r = row_Var r).
  { intros r Hr. unfold sr'.
    destruct (AtomSetImpl.mem r Vr) eqn:E1.
    - apply AtomSetFacts.mem_iff in E1. unfold Vr in E1. apply AtomSetFacts.diff_iff in E1.
      exfalso. apply (proj2 E1). apply HGPr. exact Hr.
    - destruct (AtomSetImpl.mem r AR) eqn:E2; [ | reflexivity ].
      apply AtomSetFacts.mem_iff in E2. unfold AR in E2. apply AtomSetFacts.diff_iff in E2.
      exfalso. apply (proj2 E2). apply AtomSetFacts.union_iff. left. exact Hr. }
  assert (Hlc' : lc_sub st' sr').
  { split.
    - intros a. unfold st'.
      destruct (AtomSetImpl.mem a V); [ exact (proj1 Hlcs a) | ].
      destruct (AtomSetImpl.mem a A); exact I.
    - intros r. unfold sr'.
      destruct (AtomSetImpl.mem r Vr); [ exact (proj2 Hlcs r) | ].
      destruct (AtomSetImpl.mem r AR); exact I. }
  assert (HW' : W = ap_typ st' sr' T1).
  { rewrite HW. apply ap_typ_ext.
    - intros a Ha. unfold st'. destruct (AtomSetImpl.mem a V) eqn:E1; [ reflexivity | ].
      apply AtomSetFacts.not_mem_iff in E1.
      assert (HaS : a `in` ftv_ctx G `union` ftv_sch (gen P T1 k rk)).
      { apply AtomSetFacts.union_iff. right. unfold ftv_sch, gen; simpl.
        apply AtomSetFacts.diff_iff. split; [ exact Ha | exact E1 ]. }
      rewrite (Hst a ltac:(intro Hc; apply E1; exact Hc)).
      destruct (AtomSetImpl.mem a A) eqn:E2; [ | reflexivity ].
      apply AtomSetFacts.mem_iff in E2. unfold A in E2. apply AtomSetFacts.diff_iff in E2.
      exfalso. exact (proj2 E2 HaS).
    - intros r Hr. unfold sr'. destruct (AtomSetImpl.mem r Vr) eqn:E1; [ reflexivity | ].
      apply AtomSetFacts.not_mem_iff in E1.
      assert (HrS : r `in` frv_ctx G `union` frv_sch (gen P T1 k rk)).
      { apply AtomSetFacts.union_iff. right. unfold frv_sch, gen; simpl.
        apply AtomSetFacts.diff_iff. split; [ exact Hr | exact E1 ]. }
      rewrite (Hsr r ltac:(intro Hc; apply E1; exact Hc)).
      destruct (AtomSetImpl.mem r AR) eqn:E2; [ | reflexivity ].
      apply AtomSetFacts.mem_iff in E2. unfold AR in E2. apply AtomSetFacts.diff_iff in E2.
      exfalso. exact (proj2 E2 HrS). }
  rewrite HW'.
  apply (proj1 typing_tsubst_gen_mut _ G v T1 Hv st' sr' G D (V `union` A `union` Vr `union` AR)
           (Sd0 `union` V `union` Vr) Sd).
  - eapply typing_uniq; exact Hv.
  - exact (supp_ok_ext2 _ _ _ _ _ _ HS0).
  - exact HS.
  - intros a. rewrite extr_dsort. unfold st'. destruct (AtomSetImpl.mem a V) eqn:E1.
    + apply AtomSetFacts.mem_iff in E1. rewrite (ext_in D0 V k a E1). apply Hsat. exact E1.
    + apply AtomSetFacts.not_mem_iff in E1. rewrite (ext_out D0 V k a E1).
      destruct (AtomSetImpl.mem a A) eqn:E2.
      * simpl. exact I.
      * apply AtomSetFacts.not_mem_iff in E2. simpl.
        destruct (AtomSetProperties.In_dec a (ftv_ctx G `union` ftv_sch (gen P T1 k rk))) as [H|H].
        -- rewrite (Hag a H). apply finer_refl.
        -- assert (Hnot : a `notin` Sd0).
           { intro Hc. apply E2. unfold A. apply AtomSetFacts.diff_iff. split; assumption. }
           rewrite (proj1 (HS0 a Hnot)). apply finer_any.
  - intros r. unfold sr'. destruct (AtomSetImpl.mem r Vr) eqn:E1.
    + apply AtomSetFacts.mem_iff in E1. rewrite (extr_in _ _ _ r E1). apply Hrks. exact E1.
    + apply AtomSetFacts.not_mem_iff in E1. rewrite (extr_out _ _ _ r E1). rewrite ext_drk.
      destruct (AtomSetImpl.mem r AR) eqn:E2.
      * split; [ simpl; exact I | intros l _; reflexivity ].
      * apply AtomSetFacts.not_mem_iff in E2.
        destruct (AtomSetProperties.In_dec r (frv_ctx G `union` frv_sch (gen P T1 k rk))) as [H|H].
        -- rewrite <- (Hagr r H). apply rkok_self.
        -- assert (Hnot : r `notin` Sd0).
           { intro Hc. apply E2. unfold AR. apply AtomSetFacts.diff_iff. split; assumption. }
           rewrite (proj2 (HS0 r Hnot)). apply rkok_any.
  - apply ctx_subst_fix; [ | | exact Hlc' ].
    + intros a Ha. apply Hst'G. exact Ha.
    + intros r Hr. apply Hsr'G. exact Hr.
  - split; [ | split; [ | exact Hlc' ] ].
    + intros a Ha. unfold st'.
      destruct (AtomSetImpl.mem a V) eqn:E1.
      * apply AtomSetFacts.mem_iff in E1. exfalso. apply Ha. fsetdec.
      * destruct (AtomSetImpl.mem a A) eqn:E2; [ | reflexivity ].
        apply AtomSetFacts.mem_iff in E2. exfalso. apply Ha. fsetdec.
    + intros r Hr. unfold sr'.
      destruct (AtomSetImpl.mem r Vr) eqn:E1.
      * apply AtomSetFacts.mem_iff in E1. exfalso. apply Hr. fsetdec.
      * destruct (AtomSetImpl.mem r AR) eqn:E2; [ | reflexivity ].
        apply AtomSetFacts.mem_iff in E2. exfalso. apply Hr. fsetdec.
  - unfold tr_compat. repeat split; intros a Ha.
    + rewrite (Hst'G a Ha). simpl. fsetdec.
    + rewrite (Hst'G a Ha). simpl. fsetdec.
    + rewrite (Hsr'G a Ha). simpl. fsetdec.
    + rewrite (Hsr'G a Ha). simpl. fsetdec.
Qed.
