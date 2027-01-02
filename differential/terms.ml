(* The calculus terms the corpus writes, read into the extracted syntax. *)

open Goat_terms

type sexp = A of string | L of sexp list

let parse (s : string) : sexp =
  let pos = ref 0 in
  let n = String.length s in
  let rec one () =
    while !pos < n && s.[!pos] = ' ' do incr pos done;
    if s.[!pos] = '(' then begin
      incr pos;
      let items = ref [] in
      while (while !pos < n && s.[!pos] = ' ' do incr pos done; s.[!pos] <> ')') do
        items := one () :: !items
      done;
      incr pos;
      L (List.rev !items)
    end else begin
      let start = !pos in
      while !pos < n && s.[!pos] <> ' ' && s.[!pos] <> '(' && s.[!pos] <> ')' do incr pos done;
      A (String.sub s start (!pos - start))
    end
  in
  one ()

let num = function A a -> int_of_string a | L _ -> failwith "not a number"

let group = function
  | L (A "grp" :: name :: tags) ->
      ([num name], List.map (function L codes -> List.map num codes | A _ -> failwith "tag") tags)
  | _ -> failwith "not a group"

let bop = function
  | "add" -> Bop_add | "sub" -> Bop_sub | "mul" -> Bop_mul | "div" -> Bop_div
  | "fdiv" -> Bop_fdiv | "rem" -> Bop_rem | "lt" -> Bop_lt | "lte" -> Bop_lte
  | "gt" -> Bop_gt | "gte" -> Bop_gte | "eq" -> Bop_eq | "ne" -> Bop_ne
  | o -> failwith ("operator " ^ o)

let rec term = function
  | A "u" -> E_unit
  | A "t" -> E_true
  | A "f" -> E_false
  | L [A "b"; i] -> E_fvar_b (num i)
  | L [A "n"; z] -> E_num (num z)
  | L [A "d"; d] -> E_dec (num d)
  | L (A "str" :: bytes) -> E_str (List.map num bytes)
  | L [A "if"; c; a; b] -> E_ite (term c, term a, term b)
  | L [A "bin"; A o; a; b] -> E_bin (term a, bop o, term b)
  | L [A "float"; e] -> E_tofloat (term e)
  | L [A "abs"; e] -> E_abs (term e)
  | L [A "app"; f; a] -> E_app (term f, term a)
  | L [A "let"; v; b] -> E_let (term v, term b)
  | L (A "rec" :: fs) -> E_rec (fields fs)
  | L [A "letrec"; L (A "rec" :: fs); b] -> E_letrec (fields fs, term b)
  | L [A "proj"; e; l] -> E_proj (term e, num l)
  | L [A "spread"; a; l; b] -> E_spread (term a, num l, term b)
  | L [A "restrict"; e; l] -> E_restrict (term e, num l)
  | L [A "con"; g; tag; payload] -> E_con (group g, num tag, term payload)
  | L (A "match" :: g :: scrutinee :: rest) -> E_match (group g, term scrutinee, arms rest)
  | L [A "try-option"; e] -> E_unfold (term e)
  | L [A "try-result"; e] -> E_fold (term e)
  | _ -> failwith "not a term"

and fields = function
  | [] -> Fs_nil
  | L [l; L [A "meth"; e]] :: rest -> Fs_meth (num l, term e, fields rest)
  | L [l; e] :: rest -> Fs_cons (num l, term e, fields rest)
  | _ -> failwith "not a field"

and arms = function
  | [] -> Arms_nil
  | [L [A "else"; e]] -> Arms_else (term e)
  | L [tag; body] :: rest -> Arms_cons (num tag, term body, arms rest)
  | _ -> failwith "not an arm"

(* The label of the one function a trap declares is free, and the checker's
   differs from the model's [diverge]. *)
let rec traps_as_diverge = function
  | E_letrec
      ( Fs_cons (l, E_abs (E_app (E_proj (E_fvar_b 1, a), E_fvar_b 0)), Fs_nil),
        E_app (E_proj (E_fvar_b 0, b), E_unit) )
    when a = l && b = l ->
      diverge
  | E_let (v, b) -> E_let (traps_as_diverge v, traps_as_diverge b)
  | E_ite (c, a, b) -> E_ite (c, traps_as_diverge a, traps_as_diverge b)
  | E_match (g, s, ars) -> E_match (g, traps_as_diverge s, arms_as_diverge ars)
  | e -> e

and arms_as_diverge = function
  | Arms_nil -> Arms_nil
  | Arms_else e -> Arms_else (traps_as_diverge e)
  | Arms_cons (tag, body, rest) -> Arms_cons (tag, traps_as_diverge body, arms_as_diverge rest)

let list_tags s =
  match parse s with
  | L [A "list"; g; empty; link] -> (group g, num empty, num link)
  | _ -> failwith "not the list tags"

let rec atoms avoiding count =
  if count = 0 then []
  else
    let a = Atom.fresh avoiding in
    a :: atoms (a :: avoiding) (count - 1)

let read_lines path =
  let channel = open_in path in
  let rec from acc =
    match input_line channel with
    | line -> from (line :: acc)
    | exception End_of_file -> List.rev acc
  in
  let lines = from [] in
  close_in channel;
  lines
