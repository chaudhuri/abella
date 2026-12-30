(*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 *)

type kind =
  | Missing_blank_before
  | Missing_blank_after_module
  | Missing_blank_after_end

type violation = { line : int; kind : kind; message : string }

let toplevel_keywords =
  [ "Axiom"; "Close"; "CoDefine"; "Define"; "End"; "Import"; "Kind";
    "Module"; "Query"; "Quit"; "Set"; "Show"; "Specification"; "Split";
    "Suspend"; "Theorem"; "Type" ]

let blank_before_keywords =
  [ "Axiom"; "CoDefine"; "Define"; "Module"; "Specification"; "Split";
    "Theorem" ]

let requires_blank_before = function
  | "Axiom" | "CoDefine" | "Define" | "Module" | "Specification" | "Split"
  | "Theorem" -> true
  | _ -> false

let is_ichar c =
  (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || c = '=' || c = '`'
  || c = '\'' || c = '?' || c = '$'

let is_bchar c =
  (c >= '0' && c <= '9') || c = '_' || c = '-' || c = '/' || c = '*'
  || c = '@' || c = '+' || c = '#' || c = '!' || c = '~'

let is_blank_char c = c = ' ' || c = '\t' || c = '\r'

type tok_kind = TIdent of string | TDot | TOther

type tok = { t_line : int; t_first : bool; t_kind : tok_kind }

type sline = {
  no : int;
  blank : bool;
  first : string option;
  toks : tok list;
}

let split_lines (s : string) : string list =
  let n = String.length s in
  if n = 0 then []
  else begin
    let lines = ref [] in
    let start = ref 0 in
    let i = ref 0 in
    while !i < n do
      if s.[!i] = '\n' then begin
        lines := String.sub s !start (!i - !start) :: !lines ;
        incr i ;
        start := !i
      end else incr i
    done ;
    if !start < n then
      lines := String.sub s !start (n - !start) :: !lines ;
    List.rev !lines
  end

type state = Normal | Block of int | InString

let lint_string ?file (input : string) : violation list =
  (* The first Module of a .thmod file needs no preceding blank line.
     Without a filename, exempt the first Module as well. *)
  let first_module_exempt =
    match file with
    | None -> true
    | Some f -> Filename.check_suffix f ".thmod"
  in
  (* The final End of a .thmod file needs no following blank line.
     Without a filename, an End at end of input is still exempt
     because nothing follows it, as with a Module header at EOF. *)
  let final_end_exempt =
    match file with
    | Some f -> Filename.check_suffix f ".thmod"
    | None -> false
  in
  let lines = split_lines input in
  let sigs : sline list ref = ref [] in
  let all_toks : tok list ref = ref [] in
  let state = ref Normal in
  let lno = ref 0 in
  List.iter
    (fun text ->
      incr lno ;
      let n = String.length text in
      let start_state = !state in
      let started_in_string = (start_state = InString) in
      let has_code = ref started_in_string in
      let toks : tok list ref = ref [] in
      let first_done = ref started_in_string in
      let first_ident : string option ref = ref None in
      let push_tok k =
        has_code := true ;
        let is_first = not !first_done in
        first_done := true ;
        (match k with
         | TIdent s when is_first -> first_ident := Some s
         | _ -> ()) ;
        toks := { t_line = !lno; t_first = is_first; t_kind = k } :: !toks
      in
      let rec scan_code i =
        match !state with
        | InString -> scan_string i
        | Block _ -> scan_block i
        | Normal ->
            if i < n then begin
              let c = text.[i] in
              if c = '%' then ()
              else if c = '/' && i + 1 < n && text.[i + 1] = '*' then begin
                state := Block 1 ;
                scan_block (i + 2)
              end else if c = '"' then begin
                push_tok TOther ;
                state := InString ;
                scan_string (i + 1)
              end else if is_blank_char c then scan_code (i + 1)
              else if c = '.' then begin
                push_tok TDot ;
                scan_code (i + 1)
              end else if is_ichar c then begin
                let j = ref (i + 1) in
                while !j < n && (is_ichar text.[!j] || is_bchar text.[!j]) do
                  incr j
                done ;
                if !j < n && text.[!j] = '.' && !j + 1 < n
                   && is_ichar text.[!j + 1] then begin
                  let k = ref !j in
                  while !k < n && text.[!k] = '.' && !k + 1 < n
                        && is_ichar text.[!k + 1] do
                    k := !k + 2 ;
                    while !k < n
                          && (is_ichar text.[!k] || is_bchar text.[!k]) do
                      incr k
                    done
                  done ;
                  push_tok TOther ;
                  scan_code !k
                end else begin
                  push_tok (TIdent (String.sub text i (!j - i))) ;
                  scan_code !j
                end
              end else begin
                push_tok TOther ;
                scan_code (i + 1)
              end
            end
      and scan_string i =
        if i < n then
          if text.[i] = '"' then begin
            state := Normal ;
            scan_code (i + 1)
          end else scan_string (i + 1)
      and scan_block i =
        (match !state with
         | Block depth ->
             if i < n then
               if text.[i] = '/' && i + 1 < n && text.[i + 1] = '*' then begin
                 state := Block (depth + 1) ;
                 scan_block (i + 2)
               end else if text.[i] = '*' && i + 1 < n
                          && text.[i + 1] = '/' then begin
                 let d = depth - 1 in
                 if d <= 0 then begin
                   state := Normal ;
                   scan_code (i + 2)
                 end else begin
                   state := Block d ;
                   scan_block (i + 2)
                 end
               end else scan_block (i + 1)
         | _ -> scan_code i)
      in
      scan_code 0 ;
      let line_toks = List.rev !toks in
      all_toks := List.rev_append line_toks !all_toks ;
      if !has_code then
        sigs :=
          { no = !lno; blank = false; first = !first_ident; toks = line_toks }
          :: !sigs
      else begin
        let all_blank =
          let rec go i = i >= n || (is_blank_char text.[i] && go (i + 1)) in
          go 0
        in
        if all_blank && start_state = Normal then
          sigs :=
            { no = !lno; blank = true; first = None; toks = [] } :: !sigs
      end)
    lines ;
  let sigs = List.rev !sigs in
  let all_toks = List.rev !all_toks in
  let violations : violation list ref = ref [] in
  let check_before prev s kw =
    match prev with
    | Some p when not p.blank ->
        violations :=
          { line = s.no;
            kind = Missing_blank_before;
            message = Printf.sprintf "missing blank line before '%s'" kw }
          :: !violations
    | _ -> ()
  in
  let seen_module = ref false in
  let rec check_r1 prev = function
    | [] -> ()
    | (s :: rest) ->
        (match s.first with
         | Some "Module" ->
             let first_module = not !seen_module in
             seen_module := true ;
             if not (first_module && first_module_exempt) then
               check_before prev s "Module"
         | Some kw when requires_blank_before kw -> check_before prev s kw
         | _ -> ()) ;
        check_r1 (Some s) rest
  in
  check_r1 None sigs ;
  let command_lines kw =
    List.filter_map
      (fun t ->
        match t.t_kind with
        | TIdent k when k = kw && t.t_first -> Some t.t_line
        | _ -> None)
      all_toks
  in
  let module_lines = command_lines "Module" in
  let end_lines = command_lines "End" in
  let sig_after e =
    let rec go = function
      | [] -> None
      | (s :: _) when s.no > e -> Some s
      | (_ :: rest) -> go rest
    in
    go sigs
  in
  let dot_after toks l =
    let rec go = function
      | [] -> None
      | (t :: rest) ->
          if t.t_line < l then go rest
          else if t.t_line = l && t.t_first then go rest
          else (match t.t_kind with
                | TDot -> Some t.t_line
                | _ -> go rest)
    in
    go toks
  in
  let check_after kind message lines =
    List.iter
      (fun l ->
        match dot_after all_toks l with
        | Some e -> begin
            match sig_after e with
            | Some s when not s.blank ->
                violations :=
                  { line = l; kind; message } :: !violations
            | _ -> ()
          end
        | None -> ())
      lines
  in
  check_after Missing_blank_after_module
    "missing blank line after 'Module'" module_lines ;
  let final_end =
    match List.rev end_lines with l :: _ -> Some l | [] -> None
  in
  let end_lines =
    if final_end_exempt then
      List.filter (fun l -> Some l <> final_end) end_lines
    else end_lines
  in
  check_after Missing_blank_after_end "missing blank line after 'End'"
    end_lines ;
  let rank = function
    | Missing_blank_before -> 0
    | Missing_blank_after_module -> 1
    | Missing_blank_after_end -> 2
  in
  List.sort
    (fun a b ->
      match compare a.line b.line with
      | 0 -> compare (rank a.kind) (rank b.kind)
      | c -> c)
    !violations

let format_line ~file v =
  Printf.sprintf "%s:%d: %s" file v.line v.message
