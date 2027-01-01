(*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 *)

open Alcotest

let lint_exe () =
  let candidates =
    [
      Filename.concat (Sys.getcwd ()) "../bin/abella_lint.exe";
      Filename.concat (Sys.getcwd ()) "_build/default/bin/abella_lint.exe";
      Filename.concat (Sys.getcwd ()) "bin/abella_lint.exe";
    ]
  in
  match List.find_opt Sys.file_exists candidates with
  | Some p -> p
  | None -> failf "Cannot find abella_lint.exe in %s" (Sys.getcwd ())

let contains_sub ~needle haystack =
  let nl = String.length needle and hl = String.length haystack in
  let rec spin i =
    i + nl <= hl && (String.sub haystack i nl = needle || spin (i + 1))
  in
  nl = 0 || spin 0

let make_temp ?(suffix = ".thm") content =
  let path, oc = Filename.open_temp_file "abella_lint_test_" suffix in
  output_string oc content ;
  close_out oc ;
  path

let with_temp ?suffix content f =
  let path = make_temp ?suffix content in
  Fun.protect ~finally:(fun () -> Sys.remove path) (fun () -> f path)

let write_file path content =
  let oc = open_out path in
  Fun.protect ~finally:(fun () -> close_out oc) (fun () ->
      output_string oc content)

let remove_quietly path =
  try Sys.remove path with Sys_error _ -> ()

(* Standard recursive fixture: a bad .thm at the root, a bad .thmod
   in [sub], plus a bad .txt in [sub] and a bad .thm in
   [node_modules], both of which recursive expansion must skip, and
   a clean .thm at the root. *)
let with_tree f =
  let root = Filename.temp_dir "" "abella_lint" in
  let sub = Filename.concat root "sub" in
  let ignored = Filename.concat root "node_modules" in
  Unix.mkdir sub 0o755 ;
  Unix.mkdir ignored 0o755 ;
  let bad = "Theorem a : true.\nTheorem b : true.\n" in
  let a = Filename.concat root "a.thm" in
  let b = Filename.concat sub "b.thmod" in
  let c_txt = Filename.concat sub "c.txt" in
  let d = Filename.concat ignored "d.thm" in
  let clean = Filename.concat root "clean.thm" in
  write_file a bad ;
  write_file b "Module Foo.\nTheorem t : true.\nEnd Foo.\n" ;
  write_file c_txt bad ;
  write_file d bad ;
  write_file clean "Theorem a : true.\n\nTheorem b : true.\n" ;
  let cleanup () =
    List.iter remove_quietly [ a; b; c_txt; d; clean ] ;
    List.iter
      (fun dir -> try Unix.rmdir dir with Unix.Unix_error _ -> ())
      [ sub; ignored; root ]
  in
  Fun.protect ~finally:cleanup (fun () -> f root a b)

let bad_source = "Theorem a : true.\nTheorem b : true.\n"

let with_custom_tree subdirs files f =
  let root = Filename.temp_dir "" "abella_lint" in
  List.iter
    (fun dir -> Unix.mkdir (Filename.concat root dir) 0o755)
    subdirs ;
  List.iter
    (fun (rel, content) -> write_file (Filename.concat root rel) content)
    files ;
  let cleanup () =
    List.iter
      (fun (rel, _) -> remove_quietly (Filename.concat root rel))
      files ;
    List.iter
      (fun dir ->
        try Unix.rmdir (Filename.concat root dir)
        with Unix.Unix_error _ -> ())
      (List.rev subdirs) ;
    try Unix.rmdir root with Unix.Unix_error _ -> ()
  in
  Fun.protect ~finally:cleanup (fun () -> f root)

let read_all ic =
  let buf = Buffer.create 256 in
  (try
     while true do
       Buffer.add_channel buf ic 4096
     done
   with End_of_file -> ()) ;
  Buffer.contents buf

(* Run the linter, capturing stdout, stderr and the exit code. *)
let run_lint args =
  let exe = lint_exe () in
  let out_r, out_w = Unix.pipe () in
  let err_r, err_w = Unix.pipe () in
  Unix.set_close_on_exec out_w ;
  Unix.set_close_on_exec err_w ;
  let argv = Array.of_list (exe :: args) in
  let pid =
    Unix.create_process exe argv Unix.stdin out_w err_w
  in
  Unix.close out_w ;
  Unix.close err_w ;
  let stdout = read_all (Unix.in_channel_of_descr out_r) in
  let stderr = read_all (Unix.in_channel_of_descr err_r) in
  let _, status = Unix.waitpid [] pid in
  let code =
    match status with
    | Unix.WEXITED c -> c
    | Unix.WSIGNALED _ | Unix.WSTOPPED _ -> -1
  in
  (code, stdout, stderr)

let test_clean () =
  with_temp "Theorem a : true.\n\nTheorem b : true.\n" (fun path ->
      let code, stdout, _stderr = run_lint [ path ] in
      check int "exit code" 0 code ;
      check string "stdout" "" stdout)

let test_bad () =
  with_temp "Theorem a : true.\nTheorem b : true.\n" (fun path ->
      let code, stdout, _stderr = run_lint [ path ] in
      check int "exit code" 1 code ;
      check string "stdout"
        (Printf.sprintf "%s:2: missing blank line before 'Theorem'\n" path)
        stdout)

let test_multiple_files () =
  with_temp "Theorem a : true.\n\nTheorem b : true.\n" (fun clean ->
      with_temp "Theorem a : true.\nTheorem b : true.\n" (fun bad ->
          let code, stdout, _ = run_lint [ clean; bad ] in
          check int "exit code" 1 code ;
          check string "stdout"
            (Printf.sprintf "%s:2: missing blank line before 'Theorem'\n" bad)
            stdout ;
          let code2, stdout2, _ = run_lint [ bad; clean ] in
          check int "exit code reversed" 1 code2 ;
          check string "stdout reversed"
            (Printf.sprintf "%s:2: missing blank line before 'Theorem'\n" bad)
            stdout2))

let test_missing_file () =
  let dir = Filename.temp_dir "" "abella_lint" in
  let missing = Filename.concat dir "abella_lint_missing_zzz.thm" in
  let code, stdout, stderr = run_lint [ missing ] in
  check int "exit code" 2 code ;
  check string "stdout" "" stdout ;
  check bool "stderr mentions path" true
    (contains_sub ~needle:missing stderr) ;
  with_temp "Theorem a : true.\nTheorem b : true.\n" (fun bad ->
      let code2, _stdout2, stderr2 = run_lint [ bad; missing ] in
      check int "exit code with bad and missing" 2 code2 ;
      check bool "stderr mentions missing path" true
        (contains_sub ~needle:missing stderr2))

let test_module_rule () =
  with_temp "Module Foo.\nTheorem t : true.\nEnd Foo.\n" (fun path ->
      let code, stdout, _stderr = run_lint [ path ] in
      check int "exit code" 1 code ;
      check string "stdout"
        (Printf.sprintf
           "%s:1: missing blank line after 'Module'\n\
            %s:2: missing blank line before 'Theorem'\n"
           path path)
        stdout)

let test_thmod_first_module () =
  with_temp ~suffix:".thmod"
    "Kind a type.\nModule Foo.\n\nEnd Foo.\n" (fun path ->
      let code, stdout, _stderr = run_lint [ path ] in
      check int "exit code" 0 code ;
      check string "stdout" "" stdout)

let test_thm_first_module () =
  with_temp "Kind a type.\nModule Foo.\n\nEnd Foo.\n" (fun path ->
      let code, stdout, _stderr = run_lint [ path ] in
      check int "exit code" 1 code ;
      check string "stdout"
        (Printf.sprintf "%s:2: missing blank line before 'Module'\n" path)
        stdout)

let test_second_module () =
  with_temp ~suffix:".thmod" "Module A.\n\nEnd A.\nModule B.\n\nEnd B.\n"
    (fun path ->
      let code, stdout, _stderr = run_lint [ path ] in
      check int "exit code" 1 code ;
      check string "stdout"
        (Printf.sprintf
           "%s:3: missing blank line after 'End'\n\
            %s:4: missing blank line before 'Module'\n"
           path path)
        stdout)

let test_end_rule () =
  with_temp "End Foo.\nTheorem t : true.\n" (fun path ->
      let code, stdout, _stderr = run_lint [ path ] in
      check int "exit code" 1 code ;
      check string "stdout"
        (Printf.sprintf
           "%s:1: missing blank line after 'End'\n\
            %s:2: missing blank line before 'Theorem'\n"
           path path)
        stdout)

let test_parse_error () =
  with_temp "Theorem foo true.\n" (fun path ->
      let code, stdout, _stderr = run_lint [ path ] in
      check int "exit code" 1 code ;
      check string "stdout"
        (Printf.sprintf "%s:1: syntax error at character 13\n" path)
        stdout)

let test_unclosed_comment () =
  with_temp "Theorem a : true.\n/* oops\n" (fun path ->
      let code, stdout, _stderr = run_lint [ path ] in
      check int "exit code" 1 code ;
      check string "stdout"
        (Printf.sprintf "%s:2: unclosed comment\n" path)
        stdout)

let test_keyword_identifier () =
  with_temp "Kind split type.\n" (fun path ->
      let code, stdout, _stderr = run_lint [ path ] in
      check int "exit code" 1 code ;
      check string "stdout"
        (Printf.sprintf "%s:1: keyword 'split' used as an identifier\n" path)
        stdout)

let test_recursive () =
  with_tree (fun root a b ->
      let code, stdout, _stderr = run_lint [ "-r"; root ] in
      check int "exit code" 1 code ;
      check string "stdout"
        (Printf.sprintf
           "%s:2: missing blank line before 'Theorem'\n\
            %s:1: missing blank line after 'Module'\n\
            %s:2: missing blank line before 'Theorem'\n"
           a b b)
        stdout)

let test_recursive_empty_dir () =
  let dir = Filename.temp_dir "" "abella_lint" in
  Fun.protect ~finally:(fun () -> Unix.rmdir dir) (fun () ->
      let code, stdout, _stderr = run_lint [ "-r"; dir ] in
      check int "exit code" 0 code ;
      check string "stdout" "" stdout)

let test_recursive_explicit_file () =
  with_temp ~suffix:".txt"
    "Theorem a : true.\nTheorem b : true.\n" (fun path ->
      let code, stdout, _stderr = run_lint [ "-r"; path ] in
      check int "exit code" 1 code ;
      check string "stdout"
        (Printf.sprintf "%s:2: missing blank line before 'Theorem'\n" path)
        stdout)

let test_recursive_missing_file () =
  let dir = Filename.temp_dir "" "abella_lint" in
  let missing = Filename.concat dir "abella_lint_missing_zzz.thm" in
  Fun.protect ~finally:(fun () -> Unix.rmdir dir) (fun () ->
      let code, stdout, stderr = run_lint [ "-r"; missing ] in
      check int "exit code" 2 code ;
      check string "stdout" "" stdout ;
      check bool "stderr mentions path" true
        (contains_sub ~needle:missing stderr))

let test_directory_without_recursive () =
  with_tree (fun root _a _b ->
      let code, stdout, stderr = run_lint [ root ] in
      check int "exit code" 2 code ;
      check string "stdout" "" stdout ;
      check string "stderr"
        (Printf.sprintf "%s: is a directory (pass -r to recurse)\n" root)
        stderr)

let test_recursive_dedup () =
  with_tree (fun root a b ->
      let expected =
        Printf.sprintf
          "%s:2: missing blank line before 'Theorem'\n\
           %s:1: missing blank line after 'Module'\n\
           %s:2: missing blank line before 'Theorem'\n"
          a b b
      in
      let code, stdout, _stderr = run_lint [ "-r"; root; root; a ] in
      check int "exit code" 1 code ;
      check string "stdout" expected stdout)

let test_recursive_ordering () =
  with_custom_tree [ "aaa"; "mid" ]
    [ ("aaa/a.thm", bad_source); ("mid/m.thm", bad_source);
      ("z.thm", bad_source) ]
    (fun root ->
      let a =
        Filename.concat root (Filename.concat "aaa" "a.thm") in
      let m =
        Filename.concat root (Filename.concat "mid" "m.thm") in
      let z = Filename.concat root "z.thm" in
      let violation path =
        Printf.sprintf "%s:2: missing blank line before 'Theorem'\n" path
      in
      let code, stdout, _stderr = run_lint [ "-r"; root ] in
      check int "exit code" 1 code ;
      check string "stdout"
        (violation a ^ violation m ^ violation z)
        stdout)

let test_recursive_symlinks () =
  if Sys.os_type <> "Unix" then ()
  else
    with_custom_tree [ "sub" ]
      [ ("real.thm", bad_source); ("sub/inner.thm", bad_source) ]
      (fun root ->
        let link = Filename.concat root "link.thm" in
        let dirlink = Filename.concat root "dirlink" in
        let dangle = Filename.concat root "sub/dangle.thm" in
        Unix.symlink "real.thm" link ;
        Unix.symlink "sub" dirlink ;
        Unix.symlink "missing.thm" dangle ;
        let cleanup_links () =
          List.iter remove_quietly [ link; dirlink; dangle ]
        in
        Fun.protect ~finally:cleanup_links (fun () ->
            let inner =
              Filename.concat root (Filename.concat "sub" "inner.thm") in
            let violation path =
              Printf.sprintf
                "%s:2: missing blank line before 'Theorem'\n" path
            in
            (* [real.thm] is the same file as [link.thm] and is
               deduplicated against it. *)
            let code, stdout, _stderr = run_lint [ "-r"; root ] in
            check int "exit code" 1 code ;
            check string "stdout"
              (violation link ^ violation inner)
              stdout ;
            let code, stdout, _stderr = run_lint [ "-r"; link ] in
            check int "exit code explicit file link" 1 code ;
            check string "stdout explicit file link"
              (violation link) stdout ;
            let code, stdout, _stderr = run_lint [ "-r"; dirlink ] in
            check int "exit code explicit dir link" 1 code ;
            check string "stdout explicit dir link"
              (violation (Filename.concat dirlink "inner.thm"))
              stdout))

let test_recursive_unreadable_dir () =
  if Sys.os_type <> "Unix" || Unix.getuid () = 0 then ()
  else
    with_custom_tree [ "noaccess" ]
      [ ("bad.thm", bad_source); ("noaccess/inner.thm", bad_source) ]
      (fun root ->
        let dir = Filename.concat root "noaccess" in
        let bad = Filename.concat root "bad.thm" in
        Unix.chmod dir 0o000 ;
        let result = run_lint [ "-r"; root ] in
        Unix.chmod dir 0o755 ;
        let code, stdout, stderr = result in
        check int "exit code" 2 code ;
        check string "stdout"
          (Printf.sprintf "%s:2: missing blank line before 'Theorem'\n" bad)
          stdout ;
        check bool "stderr mentions path" true
          (contains_sub ~needle:dir stderr) ;
        check bool "stderr has no duplicated path" false
          (contains_sub ~needle:(Printf.sprintf "%s: %s" dir dir) stderr))

let () =
  Alcotest.run "abella_lint_cli"
    [
      ( "cli",
        [
          test_case "clean file" `Quick test_clean;
          test_case "bad file" `Quick test_bad;
          test_case "multiple files" `Quick test_multiple_files;
          test_case "missing file" `Quick test_missing_file;
          test_case "module rule" `Quick test_module_rule;
          test_case "thmod first module" `Quick test_thmod_first_module;
          test_case "thm first module" `Quick test_thm_first_module;
          test_case "second module" `Quick test_second_module;
          test_case "end rule" `Quick test_end_rule;
          test_case "parse error" `Quick test_parse_error;
          test_case "unclosed comment" `Quick test_unclosed_comment;
          test_case "keyword identifier" `Quick test_keyword_identifier;
          test_case "recursive directory" `Quick test_recursive;
          test_case "recursive empty directory" `Quick
            test_recursive_empty_dir;
          test_case "recursive explicit file" `Quick
            test_recursive_explicit_file;
          test_case "recursive missing file" `Quick
            test_recursive_missing_file;
          test_case "directory without -r" `Quick
            test_directory_without_recursive;
          test_case "recursive dedup" `Quick test_recursive_dedup;
          test_case "recursive ordering" `Quick test_recursive_ordering;
          test_case "recursive symlinks" `Quick test_recursive_symlinks;
          test_case "recursive unreadable directory" `Quick
            test_recursive_unreadable_dir;
        ] );
    ]
