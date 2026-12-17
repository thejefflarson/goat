(* Deciding loops (Completeness/Loops/Free.v) for the differential test against the
   checker's cycle cuts (slice S2 of 7.8bf).

   [loops_count e] interns the terms of [cgen_prog e] as nodes, closes the
   equations by union-find (decomposing arrows, groups and records, a record
   label by label over the program's labels), merges congruent nodes until
   nothing changes, and counts the live held triples whose field reaches
   itself through one or more steps.  It first closes the rule equations
   alone, to find which triples are live.  Every loop is bounded by fuel. *)

Require Stdlib.FSets.FMapPositive.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Defs.
Require Import Goat.Completeness.Loops.Equations.
Require Import Stdlib.Lists.List.
Import ListNotations.

Module PM := Stdlib.FSets.FMapPositive.PositiveMap.
Module Pos := BinPos.Pos.
Notation positive := BinNums.positive.

Inductive trie : Type := TN (v : option positive) (kids : PM.t trie).

Definition tempty : trie := TN None (PM.empty _).

Fixpoint tfind (k : list positive) (t : trie) : option positive :=
  match k, t with
  | nil, TN v _ => v
  | x :: k', TN _ m => match PM.find x m with Some t' => tfind k' t' | None => None end
  end.

Fixpoint tadd (k : list positive) (v : positive) (t : trie) : trie :=
  match k, t with
  | nil, TN _ m => TN (Some v) m
  | x :: k', TN w m =>
      let t' := match PM.find x m with Some t' => t' | None => tempty end in
      TN w (PM.add x (tadd k' v t') m)
  end.

Inductive shape : Type :=
  | SHArr (a b : positive)
  | SHRec (r : positive)
  | SHGrp (w : list positive) (a : positive)
  | SHC (c : positive).

Inductive desc : Type :=
  | DTy (own : list shape)
  | DRow
  | DEmpty
  | DExt (l : nat) (t r : positive)
  | DMaybe (l : nat) (p t r : positive).

Record st : Type := mkS {
  tr : trie; ds : PM.t desc; par : PM.t positive; shp : PM.t (list shape); nxt : positive }.

Definition st0 : st := mkS tempty (PM.empty _) (PM.empty _) (PM.empty _) BinNums.xH.

Definition pn (n : nat) : positive := Pos.of_succ_nat n.

Definition intern (k : list positive) (d : desc) (s : st) : st * positive :=
  match tfind k (tr s) with
  | Some i => (s, i)
  | None =>
      let i := nxt s in
      let sh := match d with DTy o => o | _ => nil end in
      (mkS (tadd k i (tr s)) (PM.add i d (ds s)) (par s) (PM.add i sh (shp s)) (Pos.succ i), i)
  end.

Definition role_key (r : grole) : list positive :=
  match r with
  | ro_ty => [pn 1] | ro_arg => [pn 2] | ro_res => [pn 3] | ro_pres => [pn 4] | ro_fld => [pn 5]
  | ro_rest => [pn 6] | ro_opnd => [pn 7] | ro_par j => [pn 8; pn j] | ro_tail => [pn 9]
  end.

Definition pos_key (p : gpos) : list positive :=
  role_key (snd p) ++ pn (length (fst p)) :: map pn (fst p).

Definition gdecl_key (w : gdecl) : list positive :=
  pn (length (fst w)) :: map pn (fst w)
  ++ concat (map (fun cs => pn (length cs) :: map pn cs) (snd w)).

Definition const (c : positive) (s : st) : st * positive := intern [c] (DTy [SHC c]) s.

Fixpoint iT (A : gty) (s : st) {struct A} : st * positive :=
  match A with
  | gt_Int => const (pn 1) s
  | gt_Float => const (pn 2) s
  | gt_Bool => const (pn 3) s
  | gt_Unit => const (pn 4) s
  | gt_String => const (pn 5) s
  | gt_Arrow A B =>
      let (s1, a) := iT A s in let (s2, b) := iT B s1 in intern [pn 6; a; b] (DTy [SHArr a b]) s2
  | gt_Record R => let (s1, r) := iR R s in intern [pn 7; r] (DTy [SHRec r]) s1
  | gt_Var p => intern (pn 8 :: pos_key p) (DTy nil) s
  | gt_Grp w A =>
      let (s1, a) := iT A s in intern (pn 9 :: a :: gdecl_key w) (DTy [SHGrp (gdecl_key w) a]) s1
  | gfld R l => let (s1, r) := iR R s in intern [pn 10; r; pn l] (DTy nil) s1
  | gpres R l => let (s1, r) := iR R s in intern [pn 11; r; pn l] (DTy nil) s1
  end
with iR (R : grow) (s : st) {struct R} : st * positive :=
  match R with
  | gw_Empty => intern [pn 12] DEmpty s
  | gw_Var p => intern (pn 13 :: pos_key p) DRow s
  | gw_Ext l T R =>
      let (s1, t) := iT T s in let (s2, r) := iR R s1 in intern [pn 14; pn l; t; r] (DExt l t r) s2
  | gw_Maybe l P T R =>
      let (s1, p) := iT P s in let (s2, t) := iT T s1 in let (s3, r) := iR R s2 in
      intern [pn 15; pn l; p; t; r] (DMaybe l p t r) s3
  | grest R l => let (s1, r) := iR R s in intern [pn 16; r; pn l] DRow s1
  end.

Definition opaque_entry (r : positive) (l : nat) (s : st) : st * (positive * positive) :=
  let (s1, p) := intern [pn 11; r; pn l] (DTy nil) s in
  let (s2, j) := intern [pn 10; r; pn l] (DTy nil) s1 in (s2, (p, j)).

(* The presence and field of label [l] in row node [r]. *)
Fixpoint entry (f : nat) (r : positive) (l : nat) (s : st) : st * (positive * positive) :=
  match f with
  | O => opaque_entry r l s
  | S f' =>
      match PM.find r (ds s) with
      | Some DEmpty =>
          let (s1, b) := const (pn 3) s in let (s2, j) := intern [pn 10; r; pn l] (DTy nil) s1 in
          (s2, (b, j))
      | Some (DExt l' t r') =>
          if Nat.eqb l l' then let (s1, u) := const (pn 4) s in (s1, (u, t)) else entry f' r' l s
      | Some (DMaybe l' p t r') => if Nat.eqb l l' then (s, (p, t)) else entry f' r' l s
      | _ => opaque_entry r l s
      end
  end.

Fixpoint find (f : nat) (s : st) (i : positive) : positive :=
  match f with
  | O => i
  | S f' => match PM.find i (par s) with Some j => find f' s j | None => i end
  end.

Definition is_row (s : st) (i : positive) : bool :=
  match PM.find i (ds s) with Some (DTy _) | None => false | _ => true end.

Fixpoint pos_list_eqb (a b : list positive) : bool :=
  match a, b with
  | nil, nil => true
  | x :: a', y :: b' => Pos.eqb x y && pos_list_eqb a' b'
  | _, _ => false
  end.

(* The child pairs two shapes of one class owe each other, if they have one
   constructor. *)
Definition same_kind (x y : shape) : option (list (positive * positive)) :=
  match x, y with
  | SHArr a b, SHArr a' b' => Some [(a, a'); (b, b')]
  | SHRec r, SHRec r' => Some [(r, r')]
  | SHGrp w a, SHGrp w' a' => if pos_list_eqb w w' then Some [(a, a')] else None
  | SHC c, SHC c' => if Pos.eqb c c' then Some nil else None
  | _, _ => None
  end.

Fixpoint meet (x : shape) (acc : list shape) : option (list (positive * positive)) :=
  match acc with
  | nil => None
  | y :: acc' => match same_kind x y with Some ps => Some ps | None => meet x acc' end
  end.

Definition merge (xs acc : list shape) : list shape * list (positive * positive) :=
  fold_left (fun '(acc, ps) x =>
    match meet x acc with Some ps' => (acc, ps' ++ ps) | None => (x :: acc, ps) end) xs (acc, nil).

Definition entries (f : nat) (L : list nat) (a b : positive) (s : st)
  : st * list (positive * positive) :=
  fold_left (fun '(s, ps) l =>
    let '(s1, (p1, f1)) := entry f a l s in
    let '(s2, (p2, f2)) := entry f b l s1 in (s2, (p1, p2) :: (f1, f2) :: ps)) L (s, nil).

Definition shapes_of (s : st) (i : positive) : list shape :=
  match PM.find i (shp s) with Some x => x | None => nil end.

Fixpoint run_decide (f : nat) (L : list nat) (q : list (positive * positive)) (s : st) {struct f} : st :=
  match f with
  | O => s
  | S f' =>
      match q with
      | nil => s
      | (a, b) :: q' =>
          let ra := find f s a in
          let rb := find f s b in
          if Pos.eqb ra rb then run_decide f' L q' s else
          let s1 := mkS (tr s) (ds s) (PM.add ra rb (par s)) (shp s) (nxt s) in
          if is_row s a then
            let (s2, ps) := entries f L a b s1 in run_decide f' L (ps ++ q') s2
          else
            let (m, ps) := merge (shapes_of s ra) (shapes_of s rb) in
            run_decide f' L (ps ++ q') (mkS (tr s1) (ds s1) (par s1) (PM.add rb m (shp s1)) (nxt s1))
      end
  end.

(* A node's own structure, read through the current classes. *)
Definition signature (f : nat) (s : st) (d : desc) : option (list positive) :=
  match d with
  | DTy [SHArr a b] => Some [pn 1; find f s a; find f s b]
  | DTy [SHRec r] => Some [pn 2; find f s r]
  | DTy [SHGrp w a] => Some (pn 3 :: find f s a :: w)
  | DExt l t r => Some [pn 4; pn l; find f s t; find f s r]
  | DMaybe l p t r => Some [pn 5; pn l; find f s p; find f s t; find f s r]
  | _ => None
  end.

Definition congruent_pairs (f : nat) (s : st) : list (positive * positive) :=
  snd (fold_left (fun '(t, ps) '(i, d) =>
    match signature f s d with
    | None => (t, ps)
    | Some k =>
        match tfind k t with
        | Some j => if Pos.eqb (find f s i) (find f s j) then (t, ps) else (t, (i, j) :: ps)
        | None => (tadd k i t, ps)
        end
    end) (PM.elements (ds s)) (tempty, nil)).

Fixpoint close (f g : nat) (L : list nat) (s : st) : st :=
  match g with
  | O => s
  | S g' =>
      match congruent_pairs f s with
      | nil => s
      | ps => close f g' L (run_decide f L ps s)
      end
  end.

Fixpoint row_labels_decide (R : grow) : list nat :=
  match R with
  | gw_Empty | gw_Var _ => nil
  | gw_Ext l T R => l :: ty_labels T ++ row_labels_decide R
  | gw_Maybe l P T R => l :: ty_labels P ++ ty_labels T ++ row_labels_decide R
  | grest R l => l :: row_labels_decide R
  end
with ty_labels (A : gty) : list nat :=
  match A with
  | gt_Arrow A B => ty_labels A ++ ty_labels B
  | gt_Record R => row_labels_decide R
  | gt_Grp _ A => ty_labels A
  | gfld R l | gpres R l => l :: row_labels_decide R
  | _ => nil
  end.

Definition intern_pairs (es : list geq) (s : st) : st * list (positive * positive) :=
  fold_left (fun '(s, ps) '(A, B) =>
    let (s1, a) := iT A s in let (s2, b) := iT B s1 in (s2, (a, b) :: ps)) es (s, nil).

(* Every row node's entries exist before the closure starts. *)
Definition all_entries (f : nat) (L : list nat) (s : st) : st :=
  fold_left (fun s '(i, d) =>
    match d with
    | DTy _ => s
    | _ => fold_left (fun s l => fst (entry f i l s)) L s
    end) (PM.elements (ds s)) s.

Definition closure (f : nat) (L : list nat) (es : list geq) : st :=
  let (s1, ps) := intern_pairs es st0 in
  let s2 := all_entries f L s1 in
  close f f L (run_decide f L ps s2).

Definition succ (f : nat) (L : list nat) (s : st) (absent : positive) (i : positive) : list positive :=
  concat (map (fun sh =>
    match sh with
    | SHArr a b => [find f s a; find f s b]
    | SHGrp _ a => [find f s a]
    | SHRec r =>
        concat (map (fun l =>
          let '(_, (p, fl)) := entry f r l s in
          if Pos.eqb (find f s p) absent then nil else [find f s fl]) L)
    | SHC _ => nil
    end) (shapes_of s (find f s i))).

Inductive reached : Type := Reached | Unreached | OutOfFuel.

(* Whether [start] reaches itself through one or more steps. *)
Fixpoint reach (f : nat) (L : list nat) (s : st) (absent start : positive)
  (stack : list positive) (seen : PM.t unit) : reached :=
  match f with
  | O => match stack with nil => Unreached | _ => OutOfFuel end
  | S f' =>
      match stack with
      | nil => Unreached
      | x :: rest =>
          let ns := succ f L s absent x in
          if existsb (Pos.eqb start) ns then Reached else
          let fresh := filter (fun n => match PM.find n seen with Some _ => false | None => true end) ns in
          reach f' L s absent start (fresh ++ rest) (fold_left (fun m n => PM.add n tt m) fresh seen)
      end
  end.

Definition is_reached (r : reached) : bool := match r with Reached => true | _ => false end.

Definition fuel : nat := Nat.pow 2 20.

Definition node_of (s : st) (A : gty) : positive := snd (iT A s).

Definition loop_labels (E : geqs) : list nat :=
  nodup Nat.eq_dec (concat (map (fun '(A, B) => ty_labels A ++ ty_labels B) (hard E)
    ++ map (fun '(P, F, V) => ty_labels P ++ ty_labels F ++ ty_labels V) (held E))).

(* The held triples whose presence the rule equations, closed in [s0], do not
   make [Bool]. *)
Definition live_held (E : geqs) (s0 : st) : list gheld :=
  filter (fun '(P, _, _) =>
    negb (Pos.eqb (find fuel s0 (node_of s0 P)) (find fuel s0 (node_of s0 gt_Bool)))) (held E).

Definition live_eqs (live : list gheld) : list geq := map (fun '(_, F, V) => (F, V)) live.

Definition reach_field (L : list nat) (s : st) (F : gty) : reached :=
  let x := find fuel s (node_of s F) in
  reach fuel L s (find fuel s (node_of s gt_Bool)) x [x] (PM.empty _).

Definition loops_count (e : exp) : nat :=
  let E := cgen_prog e in
  let L := loop_labels E in
  let live := live_held E (closure fuel L (hard E)) in
  let s := closure fuel L (hard E ++ live_eqs live) in
  length (filter (fun '(_, F, _) => is_reached (reach_field L s F)) live).

Example loops_two_spreads : loops_count LoopExamples.two_spreads = 2.
Proof. vm_compute. reflexivity. Qed.

Example loops_poly_let : loops_count LoopExamples.poly_let = 0.
Proof. vm_compute. reflexivity. Qed.

(* Whether [loops_count] ran out of fuel anywhere.  Each [_out] retraces one
   fuelled function on the same states and is [true] when that function hit
   fuel 0 at a point where more fuel would have changed its result; the
   differential fails on such a program, since its count is then not the
   closure the procedure means. *)

Definition has_parent (s : st) (i : positive) : bool :=
  match PM.find i (par s) with Some _ => true | None => false end.

Fixpoint find_out (f : nat) (s : st) (i : positive) : bool :=
  match f with
  | O => has_parent s i
  | S f' => match PM.find i (par s) with Some j => find_out f' s j | None => false end
  end.

Fixpoint entry_out (f : nat) (r : positive) (l : nat) (s : st) : bool :=
  match PM.find r (ds s), f with
  | Some DEmpty, O | Some (DExt _ _ _), O | Some (DMaybe _ _ _ _), O => true
  | Some (DExt l' _ r'), S f' | Some (DMaybe l' _ _ r'), S f' =>
      if Nat.eqb l l' then false else entry_out f' r' l s
  | _, _ => false
  end.

Definition entries_out (f : nat) (L : list nat) (a b : positive) (s : st) : bool :=
  snd (fold_left (fun '(s, o) l =>
    let s1 := fst (entry f a l s) in
    (fst (entry f b l s1), o || entry_out f a l s || entry_out f b l s1)) L (s, false)).

Fixpoint run_out (f : nat) (L : list nat) (q : list (positive * positive)) (s : st) {struct f} : bool :=
  match f, q with
  | _, nil => false
  | O, _ :: _ => true
  | S f', (a, b) :: q' =>
      find_out f s a || find_out f s b ||
      let ra := find f s a in
      let rb := find f s b in
      if Pos.eqb ra rb then run_out f' L q' s else
      let s1 := mkS (tr s) (ds s) (PM.add ra rb (par s)) (shp s) (nxt s) in
      if is_row s a then
        entries_out f L a b s1 || let (s2, ps) := entries f L a b s1 in run_out f' L (ps ++ q') s2
      else
        let (m, ps) := merge (shapes_of s ra) (shapes_of s rb) in
        run_out f' L (ps ++ q') (mkS (tr s1) (ds s1) (par s1) (PM.add rb m (shp s1)) (nxt s1))
  end.

Definition found_out (f : nat) (s : st) : bool :=
  existsb (fun '(i, _) => find_out f s i) (PM.elements (ds s)).

(* Every [find] and [entry] on a node of [s] has enough fuel. *)
Definition state_out (f : nat) (L : list nat) (s : st) : bool :=
  found_out f s || existsb (fun '(i, _) => existsb (fun l => entry_out f i l s) L)
    (PM.elements (ds s)).

Fixpoint close_out (f g : nat) (L : list nat) (s : st) : bool :=
  found_out f s ||
  match congruent_pairs f s, g with
  | nil, _ => false
  | _ :: _, O => true
  | ps, S g' => run_out f L ps s || close_out f g' L (run_decide f L ps s)
  end.

Definition all_entries_out (f : nat) (L : list nat) (s : st) : bool :=
  snd (fold_left (fun '(s, o) '(i, d) =>
    match d with
    | DTy _ => (s, o)
    | _ => fold_left (fun '(s, o) l => (fst (entry f i l s), o || entry_out f i l s)) L (s, o)
    end) (PM.elements (ds s)) (s, false)).

Definition closure_out (f : nat) (L : list nat) (es : list geq) : bool :=
  let (s1, ps) := intern_pairs es st0 in
  let s2 := all_entries f L s1 in
  all_entries_out f L s1 || run_out f L ps s2 || close_out f f L (run_decide f L ps s2).

Definition is_out (r : reached) : bool := match r with OutOfFuel => true | _ => false end.

Definition loops_fuel_out (e : exp) : bool :=
  let E := cgen_prog e in
  let L := loop_labels E in
  let s0 := closure fuel L (hard E) in
  let live := live_held E s0 in
  let s := closure fuel L (hard E ++ live_eqs live) in
  closure_out fuel L (hard E) || state_out fuel L s0
  || closure_out fuel L (hard E ++ live_eqs live) || state_out fuel L s
  || existsb (fun '(_, F, _) => is_out (reach_field L s F)) live.

Example fuel_two_spreads : loops_fuel_out LoopExamples.two_spreads = false.
Proof. vm_compute. reflexivity. Qed.

Example fuel_poly_let : loops_fuel_out LoopExamples.poly_let = false.
Proof. vm_compute. reflexivity. Qed.

Example fuel_short_closure :
  let E := cgen_prog LoopExamples.two_spreads in closure_out 3 (loop_labels E) (hard E) = true.
Proof. vm_compute. reflexivity. Qed.
