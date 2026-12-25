(* Runs the extracted [untry] on each program as the checker reads it before its
   [?] rewrite, and compares the result with what the rewrite made of it. *)

open Goat_tries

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

let wrapper s =
  match parse s with
  | L [A "wrap"; g; failure; success] -> (group g, (num failure, num success))
  | _ -> failwith "not a wrapper"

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

let () =
  let lines = read_lines Sys.argv.(1) in
  match lines with
  | header :: programs when programs <> [] ->
      let w =
        match String.split_on_char '\t' header with
        | ["W"; option; result] ->
            let option = wrapper option and result = wrapper result in
            fun is_result -> if is_result then result else option
        | _ -> failwith "no wrapper line"
      in
      let differ =
        List.filter_map
          (fun line ->
            match String.split_on_char '\t' line with
            | [pre; post; source] ->
                if untry w (term (parse pre)) = term (parse post) then None else Some source
            | _ -> failwith ("bad line: " ^ line))
          programs
      in
      Printf.printf "tries: %d programs, %d differ\n" (List.length programs) (List.length differ);
      List.iter (Printf.printf "  differs: %s\n") differ;
      if differ <> [] then exit 1
  | _ ->
      prerr_endline "tries: nothing to compare";
      exit 1
