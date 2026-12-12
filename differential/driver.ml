(* Differential test driver (ADR 0037, decision 6).

   Reads the file `cargo run -p goat_checker --example core_corpus` writes, one
   program per line:

       MODE <TAB> SEXP <TAB> VERDICT <TAB> SOURCE

   MODE is `U` when every function and call in the program has one parameter
   or argument (the Coq calculus is curried, so the two languages agree on the
   whole program) and `N` when some has several (the Rust checker accepts only
   saturated calls, which the curried calculus also accepts, so only an
   acceptance can be compared).  SEXP is the program as a locally nameless
   term; VERDICT is `ERR` or `OK <canonical type>`.  MODE is `R` when the
   checker gives some part of the program a recursive type.  Its canonical
   type may then contain `(mu mK. T)`, a recursive type whose bound variable
   `mK` is named by its depth, and is compared as a regular tree: two types
   are equal when their unfoldings are, up to renaming of variables.  The
   algorithm builds recursive types and the coercions they need only up to a
   head `fold` or `unfold` (a deeper difference is a deep coercion, which it
   refuses); a program it refuses is counted, not compared.

   Runs the extracted, proven algorithm on each program and fails on any
   disagreement in acceptance or in the type up to renaming of variables. *)

open Goat_infer

(* ---- the program syntax ---- *)

type sexp = Atom of string | List of sexp list

let tokenize s =
  let n = String.length s in
  let rec go i acc =
    if i >= n then List.rev acc
    else
      match s.[i] with
      | ' ' | '\t' -> go (i + 1) acc
      | '(' -> go (i + 1) ("(" :: acc)
      | ')' -> go (i + 1) (")" :: acc)
      | _ ->
          let j = ref i in
          while !j < n && s.[!j] <> ' ' && s.[!j] <> '(' && s.[!j] <> ')' do incr j done;
          go !j (String.sub s i (!j - i) :: acc)
  in
  go 0 []

let parse_sexp s =
  let rec one = function
    | "(" :: rest ->
        let rec items acc = function
          | ")" :: rest -> (List (List.rev acc), rest)
          | toks ->
              let x, rest = one toks in
              items (x :: acc) rest
        in
        items [] rest
    | tok :: rest when tok <> ")" -> (Atom tok, rest)
    | _ -> failwith "malformed s-expression"
  in
  match one (tokenize s) with x, [] -> x | _ -> failwith "trailing tokens"

let int_of = function Atom a -> int_of_string a | List _ -> failwith "expected a number"

let bop_of = function
  | "add" -> Bop_add
  | "sub" -> Bop_sub
  | "mul" -> Bop_mul
  | "div" -> Bop_div
  | "fdiv" -> Bop_fdiv
  | "rem" -> Bop_rem
  | "lt" -> Bop_lt
  | "lte" -> Bop_lte
  | "gt" -> Bop_gt
  | "gte" -> Bop_gte
  | "eq" -> Bop_eq
  | "ne" -> Bop_ne
  | o -> failwith ("unknown operator " ^ o)

let gdecl_of = function
  | List (Atom "grp" :: name :: tags) ->
      ( [ int_of name ],
        List.map (function List codes -> List.map int_of codes | _ -> failwith "malformed group") tags )
  | _ -> failwith "malformed group"

let rec fields_of fields =
  List.fold_right
    (fun f rest ->
      match f with
      | List [ l; List [ Atom "meth"; e ] ] -> Fs_meth (int_of l, exp_of e, rest)
      | List [ l; e ] -> Fs_cons (int_of l, exp_of e, rest)
      | _ -> failwith "malformed field")
    fields Fs_nil

and exp_of = function
  | Atom "t" -> E_true
  | Atom "f" -> E_false
  | Atom "u" -> E_unit
  | List [ Atom "d"; k ] -> E_dec (int_of k)
  | List (Atom "str" :: bytes) -> E_str (List.map int_of bytes)
  | List [ Atom "if"; c; a; b ] -> E_ite (exp_of c, exp_of a, exp_of b)
  | List [ Atom "bin"; Atom o; a; b ] -> E_bin (exp_of a, bop_of o, exp_of b)
  | List [ Atom "float"; e ] -> E_tofloat (exp_of e)
  | List [ Atom "b"; i ] -> E_fvar_b (int_of i)
  | List [ Atom "h"; k ] -> E_fvar_f (oa (int_of k))
  | List [ Atom "n"; k ] -> E_num (int_of k)
  | List [ Atom "abs"; e ] -> E_abs (exp_of e)
  | List [ Atom "app"; f; a ] -> E_app (exp_of f, exp_of a)
  | List [ Atom "let"; v; b ] -> E_let (exp_of v, exp_of b)
  | List [ Atom "proj"; e; l ] -> E_proj (exp_of e, int_of l)
  | List (Atom "rec" :: fields) -> E_rec (fields_of fields)
  | List [ Atom "spread"; e; l; v ] -> E_spread (exp_of e, int_of l, exp_of v)
  | List [ Atom "restrict"; e; l ] -> E_restrict (exp_of e, int_of l)
  | List [ Atom "letrec"; List (Atom "rec" :: fields); body ] ->
      E_letrec (fields_of fields, exp_of body)
  | List [ Atom "con"; w; tg; payload ] -> E_con (gdecl_of w, int_of tg, exp_of payload)
  | List (Atom "match" :: w :: scrutinee :: arms) ->
      E_match (gdecl_of w, exp_of scrutinee, arms_of arms)
  | _ -> failwith "malformed term"

and arms_of arms =
  List.fold_right
    (fun a rest ->
      match a, rest with
      | List [ Atom "else"; e ], Arms_nil -> Arms_else (exp_of e)
      | List [ tg; e ], _ -> Arms_cons (int_of tg, exp_of e, rest)
      | _ -> failwith "malformed arm")
    arms Arms_nil

(* A foreign function's type: curried arrows over the boundary types. *)
let rec host_typ = function
  | Atom "float" -> Typ_Float
  | Atom "int" -> Typ_Int
  | Atom "bool" -> Typ_Bool
  | Atom "unit" -> Typ_Unit
  | Atom "str" -> Typ_String
  | List [ Atom "arr"; a; b ] -> Typ_Arrow (host_typ a, host_typ b)
  | _ -> failwith "malformed host type"

(* ---- the canonical type ---- *)

(* A group's number and the types in its parameter slots: the group type's
   argument is the spine [T0 -> T1 -> ... -> Unit]. *)
let group_parts w a =
  let rec params = function Typ_Arrow (t, rest) -> t :: params rest | _ -> [] in
  match fst w with [ n ] -> (n, params a) | _ -> failwith "malformed group"

(* Fields in label order (a stable sort, so equal labels keep their order, which
   is the scoped-label equivalence), variables numbered by first occurrence. *)
let canonical_type d t =
  let vars = ref [] in
  let name a =
    let a = Atom.nat_of a in
    match List.assoc_opt a !vars with
    | Some i -> i
    | None ->
        let i = List.length !vars in
        vars := (a, i) :: !vars;
        i
  in
  let b = Buffer.create 64 in
  let rec typ = function
    | Typ_Int -> Buffer.add_string b "Number"
    | Typ_Float -> Buffer.add_string b "Float"
    | Typ_Bool -> Buffer.add_string b "Bool"
    | Typ_Unit -> Buffer.add_string b "Unit"
    | Typ_String -> Buffer.add_string b "String"
    | Typ_Arrow (x, y) ->
        Buffer.add_char b '(';
        typ x;
        Buffer.add_string b " -> ";
        typ y;
        Buffer.add_char b ')'
    | Typ_Record r ->
        (* A presence entry is a field when its presence is Unit, absent (and
           dropped) when it is Bool, and keeps its presence variable otherwise. *)
        let rec spine fields = function
          | Row_Empty -> (List.rev fields, None)
          | Row_Var a -> (List.rev fields, Some a)
          | Row_Ext (l, t, rest) -> spine ((l, None, t) :: fields) rest
          | Row_Maybe (l, Typ_Unit, t, rest) -> spine ((l, None, t) :: fields) rest
          | Row_Maybe (_, Typ_Bool, _, rest) -> spine fields rest
          | Row_Maybe (l, p, t, rest) -> spine ((l, Some p, t) :: fields) rest
        in
        let fields, tail = spine [] r in
        let fields = List.stable_sort (fun (l, _, _) (m, _, _) -> compare l m) fields in
        Buffer.add_char b '{';
        List.iteri
          (fun i (l, pres, t) ->
            if i > 0 then Buffer.add_string b ", ";
            Buffer.add_string b (Printf.sprintf "l%d" l);
            (match pres with
            | None -> ()
            | Some (Typ_Var a) -> Buffer.add_string b (Printf.sprintf "^v%d" (name a))
            | Some _ -> Buffer.add_string b "^?");
            Buffer.add_string b ": ";
            typ t)
          fields;
        (match tail with
        | None -> ()
        | Some a ->
            Buffer.add_string b (if fields = [] then "| " else " | ");
            Buffer.add_string b (Printf.sprintf "v%d" (name a)));
        Buffer.add_char b '}'
    | Typ_Var a -> (
        match d.dsort a with
        | K_Literal -> Buffer.add_string b "Number"
        | _ -> Buffer.add_string b (Printf.sprintf "v%d" (name a)))
    | Typ_Grp (w, a) ->
        let n, params = group_parts w a in
        Buffer.add_string b (Printf.sprintf "(grp %d" n);
        List.iter (fun p -> Buffer.add_char b ' '; typ p) params;
        Buffer.add_char b ')'
  in
  typ t;
  Buffer.contents b


(* ---- types as regular trees ---- *)

type tree =
  | TNum | TFloat | TBool | TUnit | TStr
  | TArrow of tree * tree
  | TRecord of (int * int option * tree) list * int option
  | TVar of int
  | TBound of int
  | TMu of int * tree
  | TGrp of int * tree list

(* The canonical text of a recursive type: `canonical_type`'s grammar with
   `(mu mK. T)` and `mK` added. *)
let tree_of_text s =
  let n = String.length s in
  let pos = ref 0 in
  let fail () = failwith ("malformed type: " ^ s) in
  let peek () = if !pos < n then s.[!pos] else '\000' in
  let eat str =
    let l = String.length str in
    if !pos + l <= n && String.sub s !pos l = str then pos := !pos + l else fail ()
  in
  let looking_at str =
    let l = String.length str in
    !pos + l <= n && String.sub s !pos l = str
  in
  let number () =
    let i = !pos in
    while !pos < n && s.[!pos] >= '0' && s.[!pos] <= '9' do incr pos done;
    if !pos = i then fail () else int_of_string (String.sub s i (!pos - i))
  in
  let rec typ () =
    if looking_at "Number" then (eat "Number"; TNum)
    else if looking_at "Float" then (eat "Float"; TFloat)
    else if looking_at "Bool" then (eat "Bool"; TBool)
    else if looking_at "Unit" then (eat "Unit"; TUnit)
    else if looking_at "String" then (eat "String"; TStr)
    else
      match peek () with
      | 'v' -> incr pos; TVar (number ())
      | 'm' -> incr pos; TBound (number ())
      | '(' ->
          incr pos;
          if looking_at "grp " then begin
            eat "grp ";
            let k = number () in
            let params = ref [] in
            while looking_at " " do eat " "; params := typ () :: !params done;
            eat ")";
            TGrp (k, List.rev !params)
          end else if looking_at "mu m" then begin
            eat "mu m";
            let k = number () in
            eat ". ";
            let body = typ () in
            eat ")";
            TMu (k, body)
          end else begin
            let a = typ () in
            eat " -> ";
            let b = typ () in
            eat ")";
            TArrow (a, b)
          end
      | '{' ->
          incr pos;
          let fields = ref [] and tail = ref None in
          let field () =
            eat "l";
            let l = number () in
            let pres = if looking_at "^v" then (eat "^v"; Some (number ())) else None in
            eat ": ";
            fields := (l, pres, typ ()) :: !fields
          in
          if looking_at "| v" then (eat "| v"; tail := Some (number ()))
          else if peek () <> '}' then begin
            field ();
            let continue = ref true in
            while !continue do
              if looking_at ", " then (eat ", "; field ())
              else if looking_at " | v" then (eat " | v"; tail := Some (number ()); continue := false)
              else continue := false
            done
          end;
          eat "}";
          TRecord (List.rev !fields, !tail)
      | _ -> fail ()
  in
  let t = typ () in
  if !pos <> n then fail () else t

(* The algorithm's type as a tree; a bound index becomes the depth of its
   binder, as in the text. *)
let tree_of_typ d t =
  let rec typ depth = function
    | Typ_Int -> TNum
    | Typ_Float -> TFloat
    | Typ_Bool -> TBool
    | Typ_Unit -> TUnit
    | Typ_String -> TStr
    | Typ_Arrow (x, y) -> TArrow (typ depth x, typ depth y)
    | Typ_Record r ->
        let rec spine fields = function
          | Row_Empty -> (List.rev fields, None)
          | Row_Var a -> (List.rev fields, Some (Atom.nat_of a))
          | Row_Ext (l, t, rest) -> spine ((l, None, typ depth t) :: fields) rest
          | Row_Maybe (l, Typ_Unit, t, rest) -> spine ((l, None, typ depth t) :: fields) rest
          | Row_Maybe (_, Typ_Bool, _, rest) -> spine fields rest
          | Row_Maybe (l, Typ_Var p, t, rest) -> spine ((l, Some (Atom.nat_of p), typ depth t) :: fields) rest
          | Row_Maybe (l, _, t, rest) -> spine ((l, Some (-1), typ depth t) :: fields) rest
        in
        let fields, tail = spine [] r in
        TRecord (List.stable_sort (fun (l, _, _) (m, _, _) -> compare l m) fields, tail)
    | Typ_Var a -> (
        match d.dsort a with K_Literal -> TNum | _ -> TVar (Atom.nat_of a))
    | Typ_Bvar i -> TBound (depth - 1 - i)
    | Typ_Mu b -> TMu (depth, typ (depth + 1) b)
    | Typ_Grp (w, a) ->
        let n, params = group_parts w a in
        TGrp (n, List.map (typ depth) params)
  in
  typ 0 t

(* Bisimulation with assumed pairs: a pair of recursive types met again is
   taken as equal, and the variables of the two sides correspond one to one. *)
let trees_equal a b =
  let left = Hashtbl.create 16 and right = Hashtbl.create 16 in
  let same_var i j =
    match Hashtbl.find_opt left i, Hashtbl.find_opt right j with
    | None, None -> Hashtbl.add left i j; Hashtbl.add right j i; true
    | Some j', Some i' -> j' = j && i' = i
    | _ -> false
  in
  let rec subst k u = function
    | TBound j when j = k -> u
    | TMu (j, body) when j = k -> TMu (j, body)
    | TMu (j, body) -> TMu (j, subst k u body)
    | TArrow (x, y) -> TArrow (subst k u x, subst k u y)
    | TGrp (n, ps) -> TGrp (n, List.map (subst k u) ps)
    | TRecord (fields, tail) ->
        TRecord (List.map (fun (l, p, t) -> (l, p, subst k u t)) fields, tail)
    | t -> t
  in
  let assumed = ref [] in
  let rec go a b =
    List.mem (a, b) !assumed
    ||
    match a, b with
    | TMu (k, body), _ -> assumed := (a, b) :: !assumed; go (subst k a body) b
    | _, TMu (k, body) -> assumed := (a, b) :: !assumed; go a (subst k b body)
    | TNum, TNum | TFloat, TFloat | TBool, TBool | TUnit, TUnit | TStr, TStr -> true
    | TArrow (x, y), TArrow (x', y') -> go x x' && go y y'
    | TGrp (n, ps), TGrp (n', ps') -> n = n' && List.length ps = List.length ps' && List.for_all2 go ps ps'
    | TRecord (f, t), TRecord (f', t') ->
        List.length f = List.length f'
        && List.for_all2
             (fun (l, p, x) (l', p', x') ->
               l = l' && (match p, p' with
                          | None, None -> true
                          | Some i, Some j -> if i < 0 || j < 0 then i = j else same_var i j
                          | _ -> false)
               && go x x')
             f f'
        && (match t, t' with
            | None, None -> true
            | Some i, Some j -> same_var i j
            | _ -> false)
    | TVar i, TVar j -> same_var i j
    | TBound i, TBound j -> i = j
    | _ -> false
  in
  go a b

(* ---- the comparison ---- *)

let fuel = 100_000

(* What the algorithm and the checker say about one program.  `Differs` carries
   a class, so a caller can tell a refusal from a wrong type: `w-refuses` (the
   checker accepts, the algorithm does not), `w-accepts` (the reverse) and
   `type` (both accept, the types differ); and the algorithm's answer. *)
type outcome =
  | Compared of char
  | Skipped of char
  | Refused of char
  | Differs of string * string

let judge mode sexp verdict =
  if String.length mode > 1 && mode.[1] = '~' then Skipped mode.[0] else
  let mode = String.sub mode 0 1 in
  let solved =
    match parse_sexp sexp with
    | List [ Atom "host"; List hosts; body ] ->
        infer_closed_host fuel (List.map host_typ hosts) (exp_of body)
    | program -> infer_closed_env fuel (exp_of program)
  in
  let ours =
    match solved with
    | Some (d, t) -> (try "OK " ^ canonical_type d t with Match_failure _ -> "OK ?")
    | None -> "ERR"
  in
  let classify () =
    if verdict = "ERR" then "w-accepts" else if ours = "ERR" then "w-refuses" else "type"
  in
  let exact () = if ours = verdict then Compared mode.[0] else Differs (classify (), ours) in
  match mode with
  | "U" -> exact ()
  | "N" -> if verdict = "ERR" then Skipped 'N' else exact ()
  | "R" | "K" -> (
      match solved with
      | None -> Refused mode.[0]
      | Some (d, t) ->
          let theirs = String.sub verdict 3 (String.length verdict - 3) in
          if verdict <> "ERR" && trees_equal (tree_of_typ d t) (tree_of_text theirs)
          then Compared mode.[0]
          else Differs (classify (), ours))
  | _ -> failwith ("unknown mode " ^ mode)

let one_line s = String.map (fun c -> if c = '\n' || c = '\t' then ' ' else c) s

let split_line line =
  match String.split_on_char '\t' line with
  | mode :: sexp :: verdict :: source -> (mode, sexp, verdict, String.concat "" source)
  | _ -> failwith "not MODE<TAB>SEXP<TAB>VERDICT<TAB>SOURCE"

(* The row-in-recursive-type (`K`) lines the algorithm refuses: a ceiling, so a
   new refusal fails the run.  A line the corpus marks `K!` must be accepted. *)
let known_row_knot_refusals = 12

let batch path =
  let ic = if path = "-" then stdin else open_in path in
  let unary = ref 0 and curried = ref 0 and skipped = ref 0 and bad = ref 0 in
  let recursive = ref 0 and rec_compared = ref 0 and rec_refused = ref 0 and row_knots = ref 0 in
  let line_no = ref 0 in
  (try
     while true do
       let line = input_line ic in
       incr line_no;
       let mode, sexp, verdict, source =
         try split_line line with Failure _ ->
           failwith (Printf.sprintf "line %d is not MODE<TAB>SEXP<TAB>VERDICT<TAB>SOURCE" !line_no)
       in
       if mode = "R" || mode = "K" then incr recursive;
       match judge mode sexp verdict with
       | Compared 'U' -> incr unary
       | Compared 'N' -> incr curried
       | Compared _ -> incr rec_compared
       | Skipped _ -> incr skipped
       | Refused m ->
           incr (if m = 'K' then row_knots else rec_refused);
           if String.length mode > 1 then begin
             incr bad;
             Printf.printf "EXPECTED ACCEPT, W refuses line %d\n" !line_no
           end;
           Printf.printf "refused line %d: %s\n" !line_no
             (if String.length source > 100 then String.sub source 0 100 ^ "..." else source)
       | Differs (_, ours) ->
           (match mode with "U" -> incr unary | "N" -> incr curried | _ -> incr rec_compared);
           incr bad;
           Printf.printf "MISMATCH line %d\n  source:  %s\n  term:    %s\n  rust:    %s\n  coq:     %s\n"
             !line_no source sexp verdict ours
     done
   with End_of_file -> ());
  Printf.printf
    "programs compared: %d (one-parameter: %d, curried accepts: %d), skipped: %d, \
     recursive-type programs: %d (compared: %d, refused: %d, of which marked K (a row inside a recursive type): %d), mismatches: %d\n"
    (!unary + !curried + !rec_compared) !unary !curried !skipped !recursive !rec_compared (!rec_refused + !row_knots) !row_knots !bad;
  if !row_knots > known_row_knot_refusals then begin
    Printf.printf "W refuses %d K lines, more than the known %d\n" !row_knots known_row_knot_refusals;
    bad := !bad + 1
  end;
  if !bad > 0 || !unary + !curried = 0 then exit 1

(* `--serve` reads one corpus line per input line and answers each with one
   line, flushed at once:

       OK                       the two agree
       SKIP <reason>            not compared (a recursive type the algorithm refuses)
       MISMATCH <class> <ours> || <theirs>
       SLOW                     the algorithm ran past `watchdog` seconds
       ERROR <message>          the line is malformed

   `--plant` inverts the checker's acceptance in every verdict, so each
   comparison of a U line differs: a harness that cannot see the planted
   divergence is not looking. *)
exception Slow

let watchdog = 10.0

let flip verdict = if verdict = "ERR" then "OK Number" else "ERR"

let serve plant =
  Sys.set_signal Sys.sigalrm (Sys.Signal_handle (fun _ -> raise Slow));
  let arm secs =
    ignore (Unix.setitimer Unix.ITIMER_REAL { Unix.it_interval = 0.0; it_value = secs })
  in
  let reply fmt = Printf.ksprintf (fun s -> print_string s; print_char '\n'; flush stdout) fmt in
  try
    while true do
      let line = input_line stdin in
      match
        let mode, sexp, verdict, _ = split_line line in
        let verdict = if plant then flip verdict else verdict in
        arm watchdog;
        let outcome = judge mode sexp verdict in
        arm 0.0;
        (outcome, verdict)
      with
      | Compared _, _ -> reply "OK"
      | Skipped _, _ -> reply "SKIP curried-rejection"
      | Refused m, _ -> reply "SKIP refused-%c" m
      | Differs (cls, ours), theirs -> reply "MISMATCH %s %s || %s" cls (one_line ours) (one_line theirs)
      | exception Slow -> reply "SLOW"
      | exception e ->
          arm 0.0;
          reply "ERROR %s" (one_line (Printexc.to_string e))
    done
  with End_of_file -> ()

(* `--loops` reads the corpus written with `--cycles`, whose first column is
   how many entries the checker cut because a record would have to contain
   itself, and compares it, on every program the checker accepts, with
   whether the program's own equations have a loop ([loops_count],
   proofs/GoatLoopsDec.v).  The corpus pins the checker's cycle programs, so
   fewer than [pinned_cuts] of them means the comparison lost its subject.
   A program on which the procedure ran out of fuel ([loops_fuel_out]) fails
   the run too: its count is not the closure the procedure means. *)
let pinned_cuts = 18

let loops path =
  let ic = open_in path in
  let agree = ref 0 and cut = ref 0 and bad = ref 0 and skipped = ref 0 and out = ref 0 in
  (try
     while true do
       match String.split_on_char '\t' (input_line ic) with
       | cuts :: mode :: sexp :: _ :: source ->
           let r1_marked = String.length mode > 1 && (mode.[1] = '~' || mode.[1] = '^') in
           if cuts = "E" || r1_marked || (String.length sexp >= 5 && String.sub sexp 0 5 = "(host") then incr skipped
           else begin
             let e = exp_of (parse_sexp sexp) in
             if loops_fuel_out e then begin
               incr out;
               Printf.printf "LOOP FUEL OUT\n  source: %s\n" (String.concat "" source)
             end;
             let ours = loops_count e > 0 in
             let theirs = int_of_string cuts > 0 in
             if ours = theirs then (incr agree; if theirs then incr cut)
             else begin
               incr bad;
               Printf.printf "LOOP MISMATCH (checker cuts %s, loops %b)\n  source: %s\n" cuts ours
                 (String.concat "" source)
             end
           end
       | _ -> failwith "not CUTS<TAB>MODE<TAB>SEXP<TAB>VERDICT<TAB>SOURCE"
     done
   with End_of_file -> ());
  Printf.printf "loop differential: %d accepted programs agree (%d with a cycle cut), skipped %d, mismatches: %d, out of fuel: %d\n"
    !agree !cut !skipped !bad !out;
  if !bad > 0 || !out > 0 || !cut < pinned_cuts then exit 1

(* Unification problems pinned by hand, each with whether a unifier exists.

   The absent clash after a fresh-tail rewrite: with l = 0, k = 1, the rows
   {l^p: Int, k^x: { | r} | t} and {k^y: {l^z: Bool | w} | r}, where t and w lack l.
   Unifying l rewrites r to {l^a: b | c}, c fresh with r's kind; the k fields then
   meet as {l^a: Int | c} and {l^z: Bool | w}, whose Int and Bool clash.  A unifier
   decides a absent and gives c the lack of l, so [absent_clash] must record that
   lack before it tests the rests. *)
let pinned_unify () =
  let p = ea 0 and t = ea 1 and r = ea 2 and x = ea 3 and y = ea 4 and z = ea 5 and w = ea 6 in
  let lacks_l = { rk_sort = K_Any; rk_lacks = (fun l -> l = 0) } in
  let any = { rk_sort = K_Any; rk_lacks = (fun _ -> false) } in
  let d = { dsort = (fun _ -> K_Any);
            drk = (fun a -> if Atom.eq_dec a t || Atom.eq_dec a w then lacks_l else any) } in
  let r1 = Row_Maybe (0, Typ_Var p, Typ_Int, Row_Maybe (1, Typ_Var x, Typ_Record (Row_Var r), Row_Var t)) in
  let r2 = Row_Maybe (1, Typ_Var y, Typ_Record (Row_Maybe (0, Typ_Var z, Typ_Bool, Row_Var w)), Row_Var r) in
  (match unify_rD 50 d r1 r2 7 with
   | Some _ -> ()
   | None ->
       print_endline "pinned unification: the absent clash after a fresh-tail rewrite found no unifier";
       exit 1);
  (* The presence of the [k] entry's [l] is [Bool] by the time its fields clash: [p] was
     decided absent inside [n], and [r] carries it into [k]. *)
  let l = 0 and nl = 2 and kl = 3 in
  let p = ea 0 and t = ea 1 and r = ea 2 and t2 = ea 3 and w2 = ea 4 and z2 = ea 5 and z3 = ea 6 and w3 = ea 7 in
  let lk a = List.exists (fun b -> Atom.eq_dec a b) [ t; t2; w2; w3 ] in
  let d = { dsort = (fun _ -> K_Any); drk = (fun a -> if lk a then lacks_l else any) } in
  let rc r = Typ_Record r in
  let r1 =
    Row_Maybe (l, Typ_Var p, Typ_Int,
      Row_Ext (nl, rc (Row_Maybe (l, Typ_Var p, Typ_Bool, Row_Var t2)),
        Row_Ext (kl, rc (Row_Maybe (l, Typ_Var z3, Typ_Bool, Row_Var w3)), Row_Var t))) in
  let r2 = Row_Ext (nl, rc (Row_Maybe (l, Typ_Var z2, Typ_Int, Row_Var w2)), Row_Ext (kl, rc (Row_Var r), Row_Var r)) in
  (match unify_rD 5000 d r1 r2 8 with
   | Some _ -> ()
   | None ->
       print_endline "pinned unification: the absent clash of an entry already read absent found no unifier";
       exit 1);
  (* A cut through an entry whose rest ends in a fresh tail.  With l = 0, k = 1 and t
     lacking l, {l^p: x, k: { | r} | t} against {k: x | r}: the rewrite binds r to
     {l^a: b | c}, c with r's kind, and the k fields meet as { | {l^p: x | c}} against x.
     Binding x cuts the l entry; the cut must record that c lacks l, or the normal form
     keeps the entry and x still occurs in it.  The unifier is p absent, x = { | t},
     r = t.  The row twin, with { | u} in place of x, cuts through [bind_row_nf]. *)
  let l = 0 and k = 1 in
  let p = ea 0 and t = ea 1 and r = ea 2 and x = ea 3 in
  let d = { dsort = (fun _ -> K_Any); drk = (fun a -> if Atom.eq_dec a t then lacks_l else any) } in
  let cut_rows f =
    (Row_Maybe (l, Typ_Var p, f, Row_Ext (k, Typ_Record (Row_Var r), Row_Var t)), Row_Ext (k, f, Row_Var r)) in
  List.iter
    (fun (what, f) ->
      let r1, r2 = cut_rows f in
      match unify_rD 500 d r1 r2 8 with
      | Some _ -> ()
      | None ->
          Printf.printf "pinned unification: the %s cut through a fresh tail found no unifier\n" what;
          exit 1)
    [ ("type", Typ_Var x); ("row", Typ_Record (Row_Var x)) ];
  (* The fresh tail of a rewrite against a rest that lacks the label.  With l = 0,
     m = 2 and s lacking m, {l^p: { | s}} against {m^p: x | s}: presenting l rewrites
     s to {l^a: b | c}, and c meets the first row's empty rest, so W records that c
     lacks l.  The run unified before that lack was recorded too, so this pins only
     that it still does; differential/rowfuzz checks the lack at the internal calls. *)
  let p = ea 0 and s = ea 1 and x = ea 2 in
  let lacks_m = { rk_sort = K_Any; rk_lacks = (fun l -> l = 2) } in
  let d = { dsort = (fun _ -> K_Any); drk = (fun a -> if Atom.eq_dec a s then lacks_m else any) } in
  let r1 = Row_Maybe (0, Typ_Var p, Typ_Record (Row_Var s), Row_Empty) in
  let r2 = Row_Maybe (2, Typ_Var p, Typ_Var x, Row_Var s) in
  if unify_rD 500 d r1 r2 3 = None then begin
    print_endline "pinned unification: the fresh tail of a rewrite against a rest lacking l found no unifier";
    exit 1
  end;
  (* A cut entry's field is dead, so a cut records no lack for the entries nested in it.
     With l = 0, k = 1, m = 2: { | r} against {l^p: {m^q: { | r} | r}, m: Int} cuts p and
     q; a lack of m on r would refuse the binding r := {m: Int} of the unifier p, q
     absent.  And {k^q: {l^p: {l^p: Int | r}} | r} against { | r}, with r lacking k,
     must not leave r lacking l, which the unifier q absent, r = {l: Int} refutes. *)
  let p = ea 0 and q = ea 1 and r = ea 2 in
  let d = { dsort = (fun _ -> K_Any); drk = (fun _ -> any) } in
  let r2 = Row_Maybe (0, Typ_Var p, Typ_Record (Row_Maybe (2, Typ_Var q, Typ_Record (Row_Var r), Row_Var r)),
                      Row_Ext (2, Typ_Int, Row_Empty)) in
  if unify_rD 500 d (Row_Var r) r2 3 = None then begin
    print_endline "pinned unification: a lack recorded inside a cut field refused the binding";
    exit 1
  end;
  let lacks_k = { rk_sort = K_Any; rk_lacks = (fun l -> l = 1) } in
  let d = { dsort = (fun _ -> K_Any); drk = (fun a -> if Atom.eq_dec a r then lacks_k else any) } in
  let r1 = Row_Maybe (1, Typ_Var q, Typ_Record (Row_Maybe (0, Typ_Var p,
             Typ_Record (Row_Maybe (0, Typ_Var p, Typ_Int, Row_Var r)), Row_Empty)), Row_Var r) in
  match unify_rD 500 d r1 (Row_Var r) 3 with
  | Some ((s, d'), _) when not (rlacksD d' 0 (s.sR r)) -> ()
  | Some _ ->
      print_endline "pinned unification: a cut recorded a lack inside its dead field";
      exit 1
  | None ->
      print_endline "pinned unification: the cut field's lack example found no unifier";
      exit 1

let () =
  match Array.to_list Sys.argv with
  | _ :: "--loops" :: path :: _ -> loops path
  | _ :: "--serve" :: rest -> serve (rest = [ "--plant" ])
  | _ :: path :: _ -> pinned_unify (); batch path
  | _ -> pinned_unify (); batch "-"
