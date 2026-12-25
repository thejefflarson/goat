(* Builds the extracted [lmatch] for each [match] on list patterns the corpus
   writes, and compares it with the term lowering made. *)

open Goat_terms
open Terms

type row = { items : int; rest : bool; result : int }

let row s =
  match String.split_on_char ':' s with
  | [ items; rest; result ] ->
      { items = int_of_string items; rest = rest = "1"; result = int_of_string result }
  | _ -> failwith ("bad row: " ^ s)

(* The names of a pattern, as the corpus spells them: the leading ones from
   [a], and [r] for the rest. *)
let spelled i = [ Char.chr (Char.code 'a' + i) ]
let rest_name = [ 'r' ]

let named r =
  List.init r.items spelled @ if r.rest then [ rest_name ] else []

(* The whole program the model says the corpus's [source] is. *)
let model (w, tge, tgl) by_name lists rows otherwise length =
  let longest = List.fold_left (fun n r -> max n r.items) 0 rows in
  let fs_length = 3 * (longest + 1) in
  match atoms [] (fs_length + 7) with
  | xs :: s :: g :: a :: b :: c :: r :: fs ->
      let var_of x =
        match x with
        | [ 'a' ] -> a
        | [ 'b' ] -> b
        | [ 'c' ] -> c
        | _ -> r
      in
      let number n =
        if lists then list_of w tge w tgl [ E_num n ] else E_num n
      in
      let arm i row =
        let body =
          if row.result < 0 then number (100 + i)
          else E_fvar_f (var_of (List.nth (named row) row.result))
        in
        { lr_items = List.init row.items spelled;
          lr_rest = (if row.rest then Some rest_name else None);
          lr_body = body }
      in
      let other = if otherwise then Some (number 99) else None in
      let value = list_of w tge w tgl (List.init length (fun i -> E_num (i + 1))) in
      let scrutinee = if by_name then E_fvar_f xs else value in
      let matched =
        lmatch var_of w tge tgl other fs (List.mapi arm rows) scrutinee s g
      in
      if by_name then E_let (value, close_exp xs matched) else matched
  | _ -> failwith "too few atoms"

let agrees line =
  match String.split_on_char '\t' line with
  | [ by_name; lists; rows; otherwise; length; tags; program; source ] ->
      let modelled =
        model (list_tags tags) (by_name = "1") (lists = "1")
          (List.map row (String.split_on_char ',' rows))
          (otherwise = "1") (int_of_string length)
      in
      if traps_as_diverge (term (parse program)) = modelled then None else Some source
  | _ -> failwith ("bad line: " ^ line)

let () =
  match read_lines Sys.argv.(1) with
  | [] ->
      prerr_endline "trees: nothing to compare";
      exit 1
  | programs ->
      let differ = List.filter_map agrees programs in
      Printf.printf "trees: %d programs, %d differ\n" (List.length programs) (List.length differ);
      List.iteri (fun i p -> if i < 20 then Printf.printf "  differs: %s\n" p) differ;
      if differ <> [] then exit 1
