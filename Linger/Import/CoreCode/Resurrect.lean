module

public import Linger.Import.CoreSpec
import Linger.Target.CoreCode.Name
import Linger.Display.CoreCode.Status
public import Terminal.CoreCode.Vt
public import Linger.Session.CoreSpec
import Linger.Target.CoreSpec

public section

namespace Linger.Import.Resurrect

def common (panes : List Pane) : List (String × String) :=
  panes.map fun pane => (pane.name, pane.dir)

def encodeName (name : String) : String :=
  "linger=" ++ name.map (fun c => if c == '.' then '~' else c)

private def projectName (session window pane : String) : Option String :=
  if session.startsWith "linger=" then
    let name := (session.drop 7).toString.map (fun c => if c == '~' then '.' else c)
    if
        window == "0" && pane == "0" && Linger.Target.Name.sanitize name == name &&
          encodeName name == session then
      some name
    else none
  else some (session ++ "-w" ++ window ++ "-p" ++ pane)

private def parseRow (home : String) (line : Nat) (fields : List String) :
    Except String (Option Pane) :=
  if fields.head? != some "pane" then .ok none
  else
    match fields with
    | [_, session, window, _, _, pane, title, cwd, _, command, savedCommand] =>
      if
          session.isEmpty || window.isEmpty || pane.isEmpty || !cwd.startsWith ":" ||
            !savedCommand.startsWith ":" then
        .error s!"malformed pane record at line {line}"
      else
        match projectName session window pane with
        | none => .error s!"malformed native session at line {line}: {session}"
        | some name =>
          let decoded := (cwd.drop 1).toString.replace "\\ " " "
          let dir :=
            if decoded == "~" then home
            else if decoded.startsWith "~/" then home ++ (decoded.drop 1).toString else decoded
          if dir.contains '\x00' || savedCommand.contains '\x00' then
            .error s!"malformed pane record at line {line}"
          else
            if Linger.Target.Name.sanitize name != name then
              .error s!"projected session is not a valid linger name at line {line}: {name}"
            else
              .ok
                (some
                  { name, dir, line,
                    details :=
                      { session, window, index := pane, title, command,
                        savedCommand := (savedCommand.drop 1).toString } })
    | _ => .error s!"malformed pane record at line {line}"

private def parseRows (home : String) (line : Nat) (seen : List String) (rows : List String) :
    Except String (List Pane) :=
  match rows with
  | [] => .ok []
  | row :: rows =>
    match parseRow home line (row.splitOn "\t") with
    | .error error => .error error
    | .ok none => parseRows home (line + 1) seen rows
    | .ok (some pane) =>
      if seen.contains pane.name then
        .error s!"duplicate projected session at line {line}: {pane.name}"
      else (parseRows home (line + 1) (pane.name :: seen) rows).map (pane :: ·)

def parseSave (home content : String) : Except String (List Pane) :=
  match parseRows home 1 [] (content.splitOn "\n") with
  | .error error => .error error
  | .ok [] => .error "no pane records in save"
  | .ok (pane :: panes) => .ok (pane :: panes)

private def layoutLeaves : List String → List (Nat × Nat)
  | [] => []
  | size :: rest =>
    let later := layoutLeaves rest
    match size.splitOn "x", rest with
    | [cols, rows], x :: y :: id :: _ =>
      match cols.toNat?, rows.toNat?, x.toNat?, y.toNat?, id.toNat? with
      | some cols, some rows, some _, some _, some _ => (cols, rows) :: later
      | _, _, _, _, _ => later
    | _, _ => later

private def layoutSizes (layout : String) : List (Nat × Nat) :=
  layoutLeaves
    ((layout.map fun c => if ['{', '}', '[', ']'].contains c then ',' else c).splitOn ",")

def preparePane (content : String) (panes : List Pane) (pane : Pane) : Pane :=
  let record :=
    ((content.splitOn "\n").map (·.splitOn "\t")).find? fun fields =>
      fields[0]? == some "window" && fields[1]? == some pane.details.session &&
        fields[2]? == some pane.details.window
  let fields := record.getD []
  let sizes := layoutSizes (fields[6]?.getD "")
  let siblings :=
    (panes.filter fun p =>
        p.details.session == pane.details.session &&
          p.details.window == pane.details.window).toArray
  let ordered :=
    siblings.qsort (fun a b => a.details.index.toNat?.getD 0 < b.details.index.toNat?.getD 0)
  let rank := ordered.toList.findIdx? (fun p => p.name == pane.name)
  let size :=
    if sizes.length == siblings.size && siblings.all (·.details.index.toNat?.isSome) then
      rank.bind (sizes[·]?)
    else none
  { pane with
    details :=
      { pane.details with
        windowTitle := ((fields[3]?.getD "").dropPrefix ":").toString,
        cols := size.map Prod.fst |>.getD 80, rows := size.map Prod.snd |>.getD 24 } }

def contentMember (pane : Pane) : Option String :=
  match projectName pane.details.session pane.details.window pane.details.index with
  | some identity =>
    if Linger.Target.Name.sanitize identity == identity then
      some
        s!"./pane_contents/pane-{pane.details.session}:{pane.details.window}.{pane.details.index}"
    else none
  | none => none

def windowName (pane : Pane) : String :=
  if pane.details.session.startsWith "linger=" || pane.details.windowTitle.isEmpty then pane.name
  else Linger.Target.Name.sanitize pane.details.windowTitle

def suffixed (base : String) (n : Nat) : String :=
  let suffix := s!"-{n}"
  String.ofList (base.toList.take (Linger.Target.Name.maxLen - suffix.length)) ++ suffix

def unique (taken : List String) (base : String) : String :=
  if !taken.contains base then base
  else
    ((List.range (taken.length + 1)).map (suffixed base <| · + 2)).find? (!taken.contains ·) |>.getD
      base

def named (panes : List Pane) : List Pane :=
  (panes.foldl
      (fun (acc : List Pane × List String) pane =>
        let name := unique acc.2 (windowName pane)
        (acc.1 ++ [{ pane with name }], acc.2 ++ [name]))
      ([], [])).1

def captureBytes (contents : String) : List UInt8 := captureInput captureLimit contents

def checkpoint (pane : Pane) (contents : Option String) :
    Linger.Session.Checkpoint.Ckpt Terminal.Vt.Vt :=
  {
    vt :=
      (((Terminal.Vt.Vt.init pane.details.cols pane.details.rows).feed
              (captureBytes (contents.getD ""))).quiesce.feed
          (commandNotice pane.details).toUTF8.toList).quiesce,
    cwd := pane.dir,
    fields :=
      paneLabels pane contents ++
        Linger.Session.Checkpoint.importDescription (paneLabels pane contents) }

def sourceName : String := "tmux"

def sourceRow (pane : Pane) : List (String × String) :=
  let labels := (paneLabels pane none).filter (·.1 != "tmux.capture")
  [("name", pane.name), ("state", "resumable"), ("status", Linger.Display.Status.name .resumable),
      ("source", sourceName)] ++
    ((Linger.Session.Checkpoint.importDescription labels ++ [("directory", pane.dir)] ++ labels).map
      fun (key, value) => (key, diagnostic value))

def listed (records : Linger.Session.Records) (panes : List Pane) : List Pane :=
  panes.filter fun pane => !records.holds pane.name

def adopt (records : Linger.Session.Records) (pane : Pane) (contents : Option String) :
    Option (Linger.Session.Checkpoint.Ckpt Terminal.Vt.Vt) :=
  if records.holds pane.name then none else some (checkpoint pane contents)

def dismissal : Linger.Session.Record := .dismissed

def dismiss (records : Linger.Session.Records) (name : String) : Linger.Session.Records :=
  { records with endings := name :: records.endings }

private def representableDir (dir : String) : Bool :=
  dir.startsWith "/" && !dir.endsWith " " && !dir.contains "  " &&
    !dir.toList.any (fun c => ['\\', '\x00', '\t', '\n', '\r', '*', '?', '[', '#'].contains c)

def renderSave (fields : List (String × String)) : Except String String :=
  match fields.find? (fun field => !representableDir field.2) with
  | some (_, dir) => .error s!"unrepresentable cwd in tmux save: {dir}"
  | none =>
    let content :=
      String.join
          (fields.map fun (name, dir) =>
            let session := encodeName name
            s!"pane\t{session}\t0\t1\t:*\t0\t{name}\t:{dir}\t1\tsh\t:\n" ++
              s!"window\t{session}\t0\t:{name}\t1\t:*\teven-horizontal\toff\n") ++
        match fields.head? with
        | none => ""
        | some (name, _) => s!"state\t{encodeName name}\t{encodeName name}\n"
    match parseSave "\x00" content with
    | .error error => .error error
    | .ok panes =>
      if common panes == fields then .ok content
      else .error "generated tmux save changed session identity or cwd"

end Linger.Import.Resurrect

namespace Linger.Import

def impl : Importer Terminal.Vt.Vt where
  listed := Resurrect.listed
  adopt := Resurrect.adopt
  dismiss := Resurrect.dismiss
  dismissal := Resurrect.dismissal
  captureLimit := Resurrect.captureLimit
  captureBytes := Resurrect.captureBytes
  checkpoint := Resurrect.checkpoint
  exportMs := Resurrect.exportMs
  commandMs := Resurrect.commandMs
  listedMs := Resurrect.listedMs

end Linger.Import
