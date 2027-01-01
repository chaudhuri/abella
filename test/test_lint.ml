(*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 *)

open Alcotest

module L = Abella_lint_lib

let violation_testable =
  let pp ppf v =
    let k =
      match v.L.kind with
      | L.Missing_blank_before -> "Missing_blank_before"
      | L.Missing_blank_after_module -> "Missing_blank_after_module"
      | L.Missing_blank_after_end -> "Missing_blank_after_end"
      | L.Keyword_identifier -> "Keyword_identifier"
      | L.Parse_error -> "Parse_error"
    in
    Format.fprintf ppf "{line=%d; kind=%s; message=%S}" v.L.line k v.L.message
  in
  testable pp ( = )

let check_violations name input expected =
  check (list violation_testable) name expected (L.lint_string input)

let before line kw =
  { L.line;
    L.kind = L.Missing_blank_before;
    L.message = Printf.sprintf "missing blank line before '%s'" kw }

let after_module line =
  { L.line;
    L.kind = L.Missing_blank_after_module;
    L.message = "missing blank line after 'Module'" }

let after_end line =
  { L.line;
    L.kind = L.Missing_blank_after_end;
    L.message = "missing blank line after 'End'" }

let parse_error line message =
  { L.line; L.kind = L.Parse_error; L.message }

let keyword_identifier line kw =
  { L.line;
    L.kind = L.Keyword_identifier;
    L.message = Printf.sprintf "keyword '%s' used as an identifier" kw }

let test_user_examples () =
  check_violations "good blank separated"
    "Theorem foo : true.\n\nTheorem bar : true.\n" [] ;
  check_violations "good blank then comment"
    "Theorem foo : true.\n\n% A comment with a blank line above\n\
     Theorem bar : true.\n" [] ;
  check_violations "bad no blank"
    "Theorem foo : true.\n\
     IH : induction on 1. intros H ; case H ; fchain IH ; search.\n\
     Theorem bar : true.\n"
    [ before 3 "Theorem" ] ;
  check_violations "bad comment does not count as blank"
    "Theorem foo : true.\n\
     IH : induction on 1. intros H ; case H ; fchain IH ; search.\n\
     % some comment\nTheorem bar : true.\n"
    [ before 4 "Theorem" ]

let test_first_exempt () =
  check_violations "first at start" "Theorem foo : true.\n" [] ;
  check_violations "first after leading comments"
    "% leading\n/* block\ncomment */\nTheorem foo : true.\n" [] ;
  check_violations "first after leading blanks" "\n\nTheorem foo : true.\n" []

let test_consecutive_bad () =
  check_violations "consecutive"
    "Theorem a : true.\nTheorem b : true.\nTheorem c : true.\n"
    [ before 2 "Theorem"; before 3 "Theorem" ]

let test_blank_whitespace () =
  check_violations "spaces and tabs blank"
    "Theorem a : true.\n  \t \nTheorem b : true.\n" []

let test_module_rules () =
  check_violations "module good"
    "Module Foo.\n\nTheorem t : true.\n\nEnd Foo.\n" [] ;
  check_violations "module then command"
    "Module Foo.\nTheorem t : true.\n"
    [ after_module 1; before 2 "Theorem" ] ;
  check_violations "module then end" "Module Foo.\nEnd Foo.\n"
    [ after_module 1 ] ;
  check_violations "module blank end" "Module Foo.\n\nEnd Foo.\n" [] ;
  check_violations "module at eof" "Module Foo.\n" [] ;
  check_violations "module then comment then command"
    "Module Foo.\n% comment\nTheorem t : true.\n"
    [ after_module 1; before 3 "Theorem" ] ;
  check_violations "module then blank then comment then command"
    "Module Foo.\n\n% comment\nTheorem t : true.\n" [] ;
  check_violations "first module exempt"
    "Kind a type.\nModule Foo.\n\nEnd Foo.\n" [] ;
  check (list violation_testable) "first module in .thm needs blank"
    [ before 2 "Module" ]
    (L.lint_string ~file:"f.thm" "Kind a type.\nModule Foo.\n\nEnd Foo.\n") ;
  check (list violation_testable) "first module in .thmod exempt"
    []
    (L.lint_string ~file:"f.thmod" "Kind a type.\nModule Foo.\n\nEnd Foo.\n") ;
  check_violations "second module needs blank"
    "Module A.\n\nEnd A.\nModule B.\n\nEnd B.\n"
    [ after_end 3; before 4 "Module" ] ;
  check_violations "nested module needs blank"
    "Module Outer.\n\nType p o.\nModule Inner.\n\nEnd Inner.\n\nEnd Outer.\n"
    [ before 4 "Module" ] ;
  check_violations "second module blank then comment"
    "Module A.\n\nEnd A.\n\n% comment\nModule B.\n\nEnd B.\n" [] ;
  check_violations "second module comment is not blank"
    "Module A.\n\nEnd A.\n% comment\nModule B.\n\nEnd B.\n"
    [ after_end 3; before 5 "Module" ] ;
  check_violations "end then command needs blank"
    "End Foo.\nTheorem t : true.\n" [ after_end 1; before 2 "Theorem" ] ;
  check_violations "end then blank then comment"
    "End Foo.\n\n% comment\nTheorem t : true.\n" [] ;
  check_violations "end then comment needs blank"
    "End Foo.\n% comment\nTheorem t : true.\n"
    [ after_end 1; before 3 "Theorem" ] ;
  check_violations "end at eof" "End Foo.\n" [] ;
  check_violations "nested end then command needs blank"
    "Module Outer.\n\nModule Inner.\n\nEnd Inner.\nType p o.\n\nEnd Outer.\n"
    [ after_end 5 ] ;
  check (list violation_testable) "final end in .thm needs blank"
    [ after_end 1; before 2 "Theorem" ]
    (L.lint_string ~file:"f.thm" "End Foo.\nTheorem t : true.\n") ;
  check (list violation_testable) "final end in .thmod exempt"
    [ before 2 "Theorem" ]
    (L.lint_string ~file:"f.thmod" "End Foo.\nTheorem t : true.\n") ;
  check (list violation_testable) "non-final end in .thmod needs blank"
    [ after_end 1 ]
    (L.lint_string ~file:"f.thmod" "End A.\nEnd B.\n")

let test_module_multiline () =
  check_violations "multiline module good"
    "Module Foo\n[T].\n\nTheorem t : true.\n" [] ;
  check_violations "multiline module bad"
    "Module Foo\n[T].\nTheorem t : true.\n"
    [ after_module 1; before 3 "Theorem" ]

let test_comments () =
  check_violations "block comment spanning lines"
    "Kind a type.\n/* comment\nmore */\nTheorem t : true.\n"
    [ before 4 "Theorem" ] ;
  check_violations "nested block comment with keywords"
    "Kind a type.\n/* /* Theorem fake */ still\nTheorem also_fake\n*/\n\
     Theorem t : true.\n"
    [ before 5 "Theorem" ] ;
  check_violations "line comment containing block opener"
    "Kind a type.\n% /* not a block\nTheorem t : true.\n"
    [ before 3 "Theorem" ] ;
  check_violations "blank inside block comment is not a separator"
    "Kind a type.\n/*\n\n*/\nTheorem t : true.\n"
    [ before 5 "Theorem" ] ;
  check_violations "comment-only lines transparent around command"
    "Theorem a : true.\n\n/* note */\n% more\nTheorem b : true.\n" [] ;
  check_violations "code plus trailing comment is code"
    "Theorem a : true. % note\nTheorem b : true.\n"
    [ before 2 "Theorem" ]

let test_strings () =
  check_violations "keywords and comment chars inside string"
    "Kind a type.\nImport \"a%/* Theorem\n%\nTheorem inner\n\".\n\
     Theorem t : true.\n"
    [ before 6 "Theorem" ] ;
  check_violations "keywords inside string are not a command"
    "Import \"Theorem fake\".\nTheorem b : true.\n"
    [ before 2 "Theorem" ]

let test_names () =
  check_violations "keyword used as type name flagged"
    "Kind split type.\n" [keyword_identifier 1 "split"] ;
  check_violations "longer names not flagged"
    "Theorem Theorems : true.\n\n\
     Theorem Theorem_x : true.\n\nTheorem theorem : true.\n" [] ;
  check_violations "uppercase Split flagged"
    "Theorem a : true.\nSplit a.\n" [ before 2 "Split" ] ;
  check_violations "hash commands not flagged" "#back.\n#reset.\n" []

let test_blank_before_keywords () =
  let command_for_keyword = function
    | "Axiom" -> "Axiom foo : true."
    | "Close" -> "Close o."
    | "CoDefine" -> "CoDefine p : o by p."
    | "Define" -> "Define p : o by p."
    | "End" -> "End Foo."
    | "Import" -> "Import \"foo\"."
    | "Kind" -> "Kind foo type."
    | "Module" -> "Module Foo."
    | "Query" -> "Query true."
    | "Quit" -> "Quit."
    | "Set" -> "Set foo bar."
    | "Show" -> "Show foo."
    | "Specification" -> "Specification \"foo\"."
    | "Split" -> "Split foo."
    | "Suspend" -> "Suspend p."
    | "Theorem" -> "Theorem foo : true."
    | "Type" -> "Type foo o."
    | kw -> failf "no example command for keyword %s" kw
  in
  List.iter
    (fun kw ->
      let input =
        if kw = "Module" then
          Printf.sprintf "Module First.\n%s\n" (command_for_keyword kw)
        else
          Printf.sprintf "Kind a type.\n%s\n" (command_for_keyword kw)
      in
      let vs = L.lint_string input in
      check bool
        (Printf.sprintf "keyword %s flagged" kw)
        true
        (List.exists
           (fun v ->
             v.L.kind = L.Missing_blank_before
             && v.L.message
                = Printf.sprintf "missing blank line before '%s'" kw)
           vs))
    L.blank_before_keywords ;
  List.iter
    (fun kw ->
      if not (List.mem kw L.blank_before_keywords) then
        check_violations (Printf.sprintf "keyword %s not flagged" kw)
          (Printf.sprintf "Kind a type.\n%s\n" (command_for_keyword kw)) [])
    L.toplevel_keywords

let test_line_endings () =
  check_violations "crlf good"
    "Theorem a : true.\r\n\r\nTheorem b : true.\r\n" [] ;
  check_violations "crlf bad"
    "Theorem a : true.\r\nTheorem b : true.\r\n"
    [ before 2 "Theorem" ] ;
  check_violations "trailing whitespace"
    "Theorem a : true.   \nTheorem b : true.\t\n"
    [ before 2 "Theorem" ] ;
  check_violations "no final newline good"
    "Theorem a : true.\n\nTheorem b : true." [] ;
  check_violations "empty" "" [] ;
  check_violations "whitespace only" "  \n\t\n" []

let test_parse_errors () =
  check_violations "syntax error"
    "Theorem foo true.\n"
    [parse_error 1 "syntax error at character 13"] ;
  check_violations "parse error after lint violations"
    "Theorem a : true.\nTheorem b : true.\nTheorem c true.\n"
    [before 2 "Theorem"; parse_error 3 "syntax error at character 11"] ;
  check_violations "unclosed comment"
    "Theorem a : true.\n/* oops\n"
    [parse_error 2 "unclosed comment"] ;
  check_violations "invalid module name"
    "Module foo.\n"
    [parse_error 1
       "Invalid module name \"foo\". \
        Module names must match [A-Z][A-Za-z0-9_]*."] ;
  check_violations "semantic error after multiline string"
    "Import \"a\nb\nc\".\nModule foo.\n"
    [parse_error 4
       "Invalid module name \"foo\". \
        Module names must match [A-Z][A-Za-z0-9_]*."] ;
  check_violations "integer literal out of range"
    "Theorem a : true.\nsearch 99999999999999999999999999.\n"
    [parse_error 2
       "Integer literal out of range: 99999999999999999999999999"] ;
  check_violations "unclosed comment mid-command"
    "Theorem a : /* oops\n"
    [parse_error 1 "unclosed comment"] ;
  check (list violation_testable) "filename containing Error:"
    [parse_error 1
       "Invalid module name \"foo\". \
        Module names must match [A-Z][A-Za-z0-9_]*."]
    (L.lint_string ~file:"Error: bad.thm" "Module foo.\n") ;
  check (list violation_testable) "filename containing line number"
    [parse_error 2
       "Invalid module name \"foo\". \
        Module names must match [A-Z][A-Za-z0-9_]*."]
    (L.lint_string ~file:"line 99.thm" "Kind a type.\nModule foo.\n") ;
  let illegal = "Kind a type.\n" ^ String.make 1 (char_of_int 1) ^ "\n" in
  check bool "illegal character" true
    (match L.lint_string illegal with
     | [v] ->
         v.L.kind = L.Parse_error && v.L.line = 2
         && String.starts_with ~prefix:"Illegal character" v.L.message
     | _ -> false) ;
  check bool "illegal character, character clause in filename" true
    (match L.lint_string ~file:"character 77: x.thm" illegal with
     | [v] ->
         v.L.kind = L.Parse_error && v.L.line = 2
         && String.starts_with ~prefix:"illegal character" v.L.message
     | _ -> false)

let test_keyword_identifiers () =
  check_violations "theorem name"
    "Theorem apply : true.\n"
    [keyword_identifier 1 "apply"] ;
  check_violations "constant in term"
    "Theorem foo : all.\n"
    [keyword_identifier 1 "all"] ;
  check_violations "binder on later line"
    "Theorem foo :\n  forall case, true.\n"
    [keyword_identifier 2 "case"] ;
  check_violations "capitalized Kind as type name"
    "Type foo Kind.\n"
    [keyword_identifier 1 "Kind"] ;
  check_violations "fchain spelling"
    "Kind fchain type.\n"
    [keyword_identifier 1 "fchain"] ;
  check_violations "tactic keywords not flagged"
    "Theorem foo : true.\n\
     IH : induction on 1. intros H ; case H ; search with apply H.\n"
    [] ;
  check_violations "keywords in comments and strings not flagged"
    "% apply split\nImport \"apply\".\n" [] ;
  check_violations "set value not flagged" "Set witnesses on.\n" [] ;
  check_violations "set key flagged"
    "Set apply on.\n"
    [keyword_identifier 1 "apply"] ;
  check_violations "alongside missing blank line"
    "Theorem a : true.\nTheorem apply : true.\n"
    [before 2 "Theorem"; keyword_identifier 2 "apply"] ;
  check_violations "incomplete set command"
    "Set witnesses on\nTheorem a : true.\n"
    [parse_error 2 "syntax error at character 1"] ;
  check_violations "set keyword value other than on flagged"
    "Set witnesses apply.\n"
    [keyword_identifier 1 "apply"] ;
  check_violations "set value after comments not flagged"
    "Set /*a*/ witnesses /*b*/ on.\n" []

let test_format_line () =
  check string "format_line"
    "f.thm:3: missing blank line before 'Theorem'"
    (L.format_line ~file:"f.thm" (before 3 "Theorem"))

let tests =
  ( "Lint",
    [
      test_case "user examples" `Quick test_user_examples;
      test_case "first command exempt" `Quick test_first_exempt;
      test_case "consecutive bad commands" `Quick test_consecutive_bad;
      test_case "blank whitespace" `Quick test_blank_whitespace;
      test_case "module rules" `Quick test_module_rules;
      test_case "multiline module" `Quick test_module_multiline;
      test_case "comments" `Quick test_comments;
      test_case "strings" `Quick test_strings;
      test_case "names" `Quick test_names;
      test_case "blank-before keywords" `Quick test_blank_before_keywords;
      test_case "line endings" `Quick test_line_endings;
      test_case "parse errors" `Quick test_parse_errors;
      test_case "keyword identifiers" `Quick test_keyword_identifiers;
      test_case "format_line" `Quick test_format_line;
    ] )
