(*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 *)

open Abella_lib

type kind =
  | Missing_blank_before
  | Missing_blank_after_module
  | Missing_blank_after_end
  | Keyword_identifier
  | Parse_error

type violation = { line : int; kind : kind; message : string }

let toplevel_keywords =
  [ "Axiom"; "Close"; "CoDefine"; "Define"; "End"; "Import"; "Kind";
    "Module"; "Query"; "Quit"; "Set"; "Show"; "Specification"; "Split";
    "Suspend"; "Theorem"; "Type" ]

let blank_before_keywords =
  [ "Axiom"; "CoDefine"; "Define"; "Module"; "Specification"; "Split";
    "Theorem" ]

let requires_blank_before kw = List.mem kw blank_before_keywords

type parsed_command = {
  keyword : string option;
  start_offset : int;
  end_offset : int;
  start_line : int;
  set_string_value : bool;
}

let top_command_keyword = function
  | Types.TheoremBlock _ -> Some "Theorem"
  | Types.Axiom _ -> Some "Axiom"
  | Types.Define (Types.Inductive, _, _) -> Some "Define"
  | Types.Define (Types.CoInductive, _, _) -> Some "CoDefine"
  | Types.Import _ | Types.ImportModule _ -> Some "Import"
  | Types.Module _ -> Some "Module"
  | Types.End _ -> Some "End"
  | Types.Specification _ -> Some "Specification"
  | Types.Query _ -> Some "Query"
  | Types.Kind _ -> Some "Kind"
  | Types.Type _ -> Some "Type"
  | Types.Close _ -> Some "Close"
  | Types.SSplit _ -> Some "Split"
  | Types.Suspend _ -> Some "Suspend"
  | Types.TopCommon _ -> None

let command_keyword = function
  | Types.ATopCommand tc -> top_command_keyword tc
  | Types.ACommand _ | Types.ACommon _ -> None

let is_set_string_command = function
  | Types.ATopCommand (Types.TopCommon (Types.Set (_, Types.Str "on"))) ->
      true
  | Types.ACommand (Types.Common (Types.Set (_, Types.Str "on"))) -> true
  | Types.ACommon (Types.Set (_, Types.Str "on")) -> true
  | _ -> false

let compute_line_starts input =
  let starts = ref [0] in
  String.iteri
    (fun i c -> if c = '\n' then starts := (i + 1) :: !starts)
    input ;
  Array.of_list (List.rev !starts)

let clamp_offset length offset = max 0 (min length offset)

(* Line numbers come from byte offsets in [input], not from the
   lexer's counters: newlines inside quoted strings do not advance
   the lexer's line number. *)
let line_of_offset line_starts offset =
  let lo = ref 0 in
  let hi = ref (Array.length line_starts - 1) in
  while !lo < !hi do
    let mid = (!lo + !hi + 1) / 2 in
    if line_starts.(mid) <= offset then lo := mid else hi := mid - 1
  done ;
  !lo + 1

let line_at input line_starts offset =
  line_of_offset line_starts (clamp_offset (String.length input) offset)

let character_column_at input line_starts offset =
  let offset = clamp_offset (String.length input) offset in
  let line = line_of_offset line_starts offset in
  offset - line_starts.(line - 1) + 1

let has_blank_line_between input line_starts from_offset to_offset =
  let from_offset = clamp_offset (String.length input) from_offset in
  let to_offset = clamp_offset (String.length input) to_offset in
  let from_line = line_of_offset line_starts from_offset in
  let to_line = line_of_offset line_starts to_offset in
  if to_line <= from_line + 1 then false
  else begin
    let seen_blank = ref false in
    let block_depth = ref 0 in
    let in_line_comment = ref false in
    let current_line = ref from_line in
    let line_blank = ref false in
    let line_in_block = ref false in
    let i = ref from_offset in
    while !i < to_offset && not !seen_blank do
      let c = input.[!i] in
      if c = '\n' then begin
        if !current_line > from_line && !current_line < to_line
           && !line_blank && not !line_in_block
        then seen_blank := true ;
        incr current_line ;
        line_blank := true ;
        line_in_block := !block_depth > 0 ;
        in_line_comment := false ;
        incr i
      end else if !in_line_comment then incr i
      else if !block_depth > 0 then begin
        line_blank := false ;
        if c = '/' && !i + 1 < to_offset && input.[!i + 1] = '*' then begin
          incr block_depth ;
          i := !i + 2
        end else if c = '*' && !i + 1 < to_offset && input.[!i + 1] = '/'
        then begin
          decr block_depth ;
          i := !i + 2
        end else incr i
      end else if c = '%' then begin
        line_blank := false ;
        in_line_comment := true ;
        incr i
      end else if c = '/' && !i + 1 < to_offset && input.[!i + 1] = '*'
      then begin
        line_blank := false ;
        block_depth := 1 ;
        i := !i + 2
      end else begin
        if c <> ' ' && c <> '\t' && c <> '\r' then line_blank := false ;
        incr i
      end
    done ;
    !seen_blank
  end

(* In a [Set key on.] command, [on] is the third name token (after
   [Set] and the key). It is a setting value, not an identifier, so
   keyword uses there are exempt from the keyword-identifier rule. *)
let set_string_value_offset input from_offset =
  let length = String.length input in
  let is_name_char c =
    (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z')
    || (c >= '0' && c <= '9') || c = '_' || c = '-' || c = '/' || c = '*'
    || c = '@' || c = '+' || c = '#' || c = '!' || c = '~' || c = '\''
    || c = '?' || c = '$' || c = '=' || c = '`'
  in
  let rec skip_block_comment i depth =
    if i >= length then i
    else if input.[i] = '/' && i + 1 < length && input.[i + 1] = '*'
    then skip_block_comment (i + 2) (depth + 1)
    else if input.[i] = '*' && i + 1 < length && input.[i + 1] = '/' then
      if depth <= 1 then i + 2 else skip_block_comment (i + 2) (depth - 1)
    else skip_block_comment (i + 1) depth
  and skip_gap i =
    if i >= length then i
    else if input.[i] = ' ' || input.[i] = '\t' || input.[i] = '\r'
            || input.[i] = '\n' then skip_gap (i + 1)
    else if input.[i] = '%' then begin
      let rec skip_line_comment j =
        if j >= length || input.[j] = '\n' then j
        else skip_line_comment (j + 1)
      in
      skip_gap (skip_line_comment i)
    end else if input.[i] = '/' && i + 1 < length
              && input.[i + 1] = '*' then
      skip_gap (skip_block_comment (i + 2) 1)
    else i
  in
  let rec spin i token_index =
    let i = skip_gap i in
    if i >= length || not (is_name_char input.[i]) then None
    else if token_index = 2 then Some i
    else begin
      let rec skip_name j =
        if j < length && is_name_char input.[j] then skip_name (j + 1)
        else j
      in
      spin (skip_name i) (token_index + 1)
    end
  in
  spin from_offset 0

let find_substring needle haystack =
  let needle_length = String.length needle in
  let haystack_length = String.length haystack in
  let rec spin i =
    if i + needle_length > haystack_length then None
    else if String.sub haystack i needle_length = needle then Some i
    else spin (i + 1)
  in
  spin 0

let flatten_message text =
  let buf = Buffer.create (String.length text) in
  let pending_space = ref false in
  String.iter
    (fun c ->
      if c = ' ' || c = '\t' || c = '\n' || c = '\r' then
        pending_space := true
      else begin
        if !pending_space && Buffer.length buf > 0 then
          Buffer.add_char buf ' ' ;
        pending_space := false ;
        Buffer.add_char buf c
      end)
    text ;
  Buffer.contents buf

let strip_leading_spaces text =
  let length = String.length text in
  let rec skip_from i =
    if i < length && text.[i] = ' ' then skip_from (i + 1) else i
  in
  let start = skip_from 0 in
  String.sub text start (length - start)

let starts_with_at text index prefix =
  let prefix_length = String.length prefix in
  index + prefix_length <= String.length text
  && String.sub text index prefix_length = prefix

let parse_digits_at text index =
  let rec spin j =
    if j < String.length text && text.[j] >= '0' && text.[j] <= '9'
    then spin (j + 1)
    else j
  in
  let stop = spin index in
  if stop = index then None
  else Some (String.sub text index (stop - index), stop)

(* Parses a flattened [File "...", line N, character M: rest] header,
   returning the line number and the rest. The filename is skipped
   as a quoted string so look-alikes inside it cannot be mistaken
   for the header fields. *)
let parse_file_header text =
  if not (starts_with_at text 0 "File \"") then None
  else begin
    let rec closing_quote i =
      if i >= String.length text then None
      else if text.[i] = '\\' then closing_quote (i + 2)
      else if text.[i] = '"' then Some i
      else closing_quote (i + 1)
    in
    match closing_quote 6 with
    | None -> None
    | Some quote ->
        if not (starts_with_at text (quote + 1) ", line ") then None
        else begin
          match parse_digits_at text (quote + 8) with
          | None -> None
          | Some (digits, after_line) ->
              if not (starts_with_at text after_line ", character ")
              then None
              else begin
                match parse_digits_at text (after_line + 12) with
                | None -> None
                | Some (_, after_character) ->
                    if after_character >= String.length text
                       || text.[after_character] <> ':'
                    then None
                    else begin
                      let start = after_character + 1 in
                      match int_of_string_opt digits with
                      | None -> None
                      | Some line ->
                          Some
                            (line,
                             strip_leading_spaces
                               (String.sub text start
                                  (String.length text - start)))
                    end
              end
        end
  end

let clean_parse_message text =
  match find_substring "\nError:" text with
  | Some i ->
      flatten_message
        (String.sub text (i + 7) (String.length text - i - 7))
  | None -> begin
      let flattened = flatten_message text in
      match parse_file_header flattened with
      | Some (_, suffix) -> suffix
      | None -> begin
          match find_substring "Error:" flattened with
          | Some i ->
              strip_leading_spaces
                (String.sub flattened (i + 6)
                   (String.length flattened - i - 6))
          | None -> flattened
        end
    end

let line_number_in_message text =
  match parse_file_header (flatten_message text) with
  | Some (line, _) -> Some line
  | None -> begin
      match find_substring "line " text with
      | None -> None
      | Some i ->
          let digit_start = i + 5 in
          let rec take_digits j acc =
            if j < String.length text && text.[j] >= '0' && text.[j] <= '9'
            then take_digits (j + 1) (acc ^ String.make 1 text.[j])
            else acc
          in
          int_of_string_opt (take_digits digit_start "")
    end

let parse_commands ~file input line_starts =
  let filename = Option.value ~default:"" file in
  let lexbuf = Lexing.from_string input in
  Lexing.set_filename lexbuf filename ;
  let commands : parsed_command list ref = ref [] in
  let error : violation option ref = ref None in
  let keyword_id_uses : (string * Lexing.position) list ref = ref [] in
  let lexbuf_start_offset () =
    clamp_offset (String.length input) lexbuf.Lexing.lex_start_p.pos_cnum
  in
  let syntax_error () =
    let offset = lexbuf_start_offset () in
    { line = line_at input line_starts offset;
      kind = Parse_error;
      message =
        Printf.sprintf "syntax error at character %d"
          (character_column_at input line_starts offset) }
  in
  let unclosed_comment_error () =
    if !Lexer.comment_level > 0 then begin
      let comment_pos = !Lexer.comment_start_pos in
      let offset =
        if comment_pos == Lexing.dummy_pos then String.length input
        else comment_pos.pos_cnum
      in
      Some
        { line = line_at input line_starts offset;
          kind = Parse_error;
          message = "unclosed comment" }
    end else None
  in
  let rec spin () =
    match Parser.any_command_start Lexer.token lexbuf with
    | command ->
        let (start, stop) = command.pos in
        let start_offset =
          clamp_offset (String.length input) start.pos_cnum
        in
        let parsed =
          { keyword = command_keyword command.el;
            start_offset;
            end_offset = clamp_offset (String.length input) stop.pos_cnum;
            start_line = line_at input line_starts start_offset;
            set_string_value = is_set_string_command command.el }
        in
        commands := parsed :: !commands ;
        spin ()
    | exception End_of_file ->
        (match unclosed_comment_error () with
         | Some violation -> error := Some violation
         | None -> ())
    | exception Parser.Error ->
        error :=
          Some
            (match unclosed_comment_error () with
             | Some violation -> violation
             | None -> syntax_error ())
    | exception Types.Reported_parse_error ->
        let raw = Output.collected_messages () in
        let message = clean_parse_message raw in
        let line =
          match !Extensions.reported_parse_error_pos with
          | Some position when position <> Lexing.dummy_pos ->
              line_at input line_starts position.pos_cnum
          | _ -> begin
              match line_number_in_message raw with
              | Some line -> line
              | None -> line_at input line_starts (lexbuf_start_offset ())
            end
        in
        error :=
          Some
            { line;
              kind = Parse_error;
              message = if message = "" then "parse error" else message }
    | exception Failure msg ->
        let message = clean_parse_message msg in
        error :=
          Some
            { line = line_at input line_starts (lexbuf_start_offset ());
              kind = Parse_error;
              message = if message = "" then "parse error" else message }
  in
  let saved_dest = !Output.dest in
  let saved_comment_level = !Lexer.comment_level in
  let saved_comment_start_pos = !Lexer.comment_start_pos in
  let saved_keyword_id_uses = !Extensions.keyword_id_uses in
  let saved_collect_keyword_id_uses =
    !Extensions.collect_keyword_id_uses
  in
  let saved_reported_parse_error_pos =
    !Extensions.reported_parse_error_pos
  in
  Fun.protect
    ~finally:(fun () ->
      Output.dest := saved_dest ;
      Lexer.comment_level := saved_comment_level ;
      Lexer.comment_start_pos := saved_comment_start_pos ;
      Extensions.keyword_id_uses := saved_keyword_id_uses ;
      Extensions.collect_keyword_id_uses :=
        saved_collect_keyword_id_uses ;
      Extensions.reported_parse_error_pos :=
        saved_reported_parse_error_pos)
    (fun () ->
      Output.dest := Output.Collect { out = [] } ;
      Lexer.comment_level := 0 ;
      Lexer.comment_start_pos := Lexing.dummy_pos ;
      Extensions.keyword_id_uses := [] ;
      Extensions.collect_keyword_id_uses := true ;
      Extensions.reported_parse_error_pos := None ;
      spin () ;
      keyword_id_uses := List.rev !Extensions.keyword_id_uses) ;
  (List.rev !commands, !error, !keyword_id_uses)

let lint_commands ~file input line_starts commands =
  (* The first Module of a .thmod file needs no preceding blank line.
     Without a filename, exempt the first Module as well. *)
  let first_module_exempt =
    match file with
    | None -> true
    | Some f -> Filename.check_suffix f ".thmod"
  in
  (* The final End of a .thmod file needs no following blank line. *)
  let final_end_exempt =
    match file with
    | Some f -> Filename.check_suffix f ".thmod"
    | None -> false
  in
  let last_end_start =
    List.fold_left
      (fun acc command ->
        match command.keyword with
        | Some "End" -> Some command.start_offset
        | _ -> acc)
      None commands
  in
  let violations : violation list ref = ref [] in
  let seen_module = ref false in
  let separated prev command =
    has_blank_line_between input line_starts prev.end_offset
      command.start_offset
  in
  let check_before prev command =
    let exempt =
      match command.keyword with
      | Some "Module" ->
          let first_module = not !seen_module in
          seen_module := true ;
          first_module && first_module_exempt
      | _ -> false
    in
    if exempt then () else begin
      match prev, command.keyword with
      | Some prev, Some kw when requires_blank_before kw
          && not (separated prev command) ->
          violations :=
            { line = command.start_line;
              kind = Missing_blank_before;
              message = Printf.sprintf "missing blank line before '%s'" kw }
            :: !violations
      | _ -> ()
    end
  in
  let check_after prev command =
    let is_final_end =
      final_end_exempt && Some prev.start_offset = last_end_start
    in
    match prev.keyword with
    | Some "Module" when not (separated prev command) ->
        violations :=
          { line = prev.start_line;
            kind = Missing_blank_after_module;
            message = "missing blank line after 'Module'" }
          :: !violations
    | Some "End" when not is_final_end && not (separated prev command) ->
        violations :=
          { line = prev.start_line;
            kind = Missing_blank_after_end;
            message = "missing blank line after 'End'" }
          :: !violations
    | _ -> ()
  in
  let rec spin prev = function
    | [] -> ()
    | (command :: rest) ->
        check_before prev command ;
        (match prev with
         | Some prev -> check_after prev command
         | None -> ()) ;
        spin (Some command) rest
  in
  spin None commands ;
  !violations

let lint_string ?file (input : string) : violation list =
  let line_starts = compute_line_starts input in
  let (commands, error, keyword_id_uses) =
    parse_commands ~file input line_starts
  in
  let violations = lint_commands ~file input line_starts commands in
  (* Keyword uses in the command that failed to parse are discarded:
     that command's shape (such as a [Set] value) was never
     established, so exemptions cannot be applied to it. *)
  let keyword_id_uses =
    match error with
    | None -> keyword_id_uses
    | Some _ ->
        let last_command_end =
          match List.rev commands with
          | [] -> 0
          | last :: _ -> last.end_offset
        in
        List.filter
          (fun ((_, position) : string * Lexing.position) ->
            position.pos_cnum < last_command_end)
          keyword_id_uses
  in
  let set_string_values =
    List.filter_map
      (fun command ->
        if command.set_string_value then
          set_string_value_offset input command.start_offset
        else None)
      commands
  in
  let keyword_violations =
    List.filter_map
      (fun ((keyword, position) : string * Lexing.position) ->
        if List.mem position.pos_cnum set_string_values then None
        else
          Some
            { line = line_at input line_starts position.pos_cnum;
              kind = Keyword_identifier;
              message =
                Printf.sprintf "keyword '%s' used as an identifier" keyword })
      keyword_id_uses
  in
  let violations =
    match error with
    | None -> keyword_violations @ violations
    | Some error -> error :: keyword_violations @ violations
  in
  let rank = function
    | Missing_blank_before -> 0
    | Missing_blank_after_module -> 1
    | Missing_blank_after_end -> 2
    | Keyword_identifier -> 3
    | Parse_error -> 4
  in
  List.sort
    (fun a b ->
      match compare a.line b.line with
      | 0 -> compare (rank a.kind) (rank b.kind)
      | c -> c)
    violations

let format_line ~file v =
  Printf.sprintf "%s:%d: %s" file v.line v.message
