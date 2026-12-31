module

public import Linger.Os.CoreSpec
public import Linger.Session.CoreSpec.Values
import Linger.Import.CoreCode.Resurrect
import Linger.Os.CoreCode.Env
import Linger.Session.CoreCode.Checkpoint
import Os.WorldCode
import Linger.Display.CoreCode.View
import Linger.Display.CoreCode.Listing
import Linger.Session.WorldCode.Paths
import Linger.Session.WorldCode.Names
import Linger.Session.WorldCode.Resume
import Linger.Session.WorldCode.Record
import Linger.Session.WorldCode.Inventory
import Os.WorldCode.Command

public section

namespace Linger.Import.Shell

open Linger.Session.Shell
open Linger.Import.Resurrect
open Os.Shell

private def context (home : Option String) : IO (System.FilePath × String) := do
  let origin ← IO.currentDir
  match home with
  | some home =>
    return (origin, home)
  | none =>
    throw
        (IO.userError
          "there is no home for a save's ~: HOME is not an absolute path and the account has no \
          absolute home")

def commandMs : Nat := Linger.Import.impl.commandMs

private def ended (pending : IO.Ref (Option (Command.Job String))) (what : String) (within : Nat) :
    IO (Command.Fed String) := do
  let deadline := (← Os.Shell.monotonicMs) + within
  repeat
    if let some output← Command.poll pending then
      return output
    unless ← Os.Shell.nap deadline 10 do
      break
  throw (IO.userError s!"{what} timed out")

private def configuredDirectory (within : Nat) : IO (Option String) := do
  let pending ← IO.mkRef (none : Option (Command.Job String))
  try
    let job ←
      match
        ←
          Command.tryStart "tmux" #["show-options", "-gqv", "@resurrect-dir"]
              (Command.text none) with
      | .ok job =>
        pure job
      | .error (.notFound _) =>
        return none
      | .error failure =>
        throw (IO.userError s!"could not execute 'tmux': {failure.why}")
    pending.set (some job)
    let output ← ended pending "tmux configuration query" within
    if output.exitCode != 0 then
      return none
    let dir := (output.stdout.dropSuffix "\n").toString
    return if dir.isEmpty then none else some dir
  finally
    Command.stop pending

private def savePath (origin : System.FilePath) (home : String) (data : Linger.Os.Env.PathRead)
    (within : Nat) : IO (Except String System.FilePath) := do
  let path : Except String String ←
    if let some dir← configuredDirectory within then
      let dir :=
        if dir == "~" then home
        else if dir.startsWith "~/" then home ++ (dir.drop 1).toString else dir
      pure (.ok (System.FilePath.mk dir / "last").toString)
    else
      let legacy := System.FilePath.mk s!"{home}/.tmux/resurrect/last"
      if ← legacy.pathExists then
        pure (.ok legacy.toString)
      else
        pure <|
            (data.value "XDG_DATA_HOME").map fun data =>
              (System.FilePath.mk (data.getD s!"{home}/.local/share") /
                  "tmux/resurrect/last").toString
  return path.map fun path =>
      let path := System.FilePath.mk path
      if path.isAbsolute then path else origin / path

private structure Save where
  path : System.FilePath
  panes : List Pane

private def readSave (origin : System.FilePath) (home : String) (data : Linger.Os.Env.PathRead)
    (within : Nat) : IO (Except String (Option Save)) := do
  match ← savePath origin home data within with
  | .error why =>
    return .error why
  | .ok save =>
    let metadata ← save.metadata.toBaseIO
    unless metadata.toOption.any (·.type == .file) do
      return .ok none
    let path ← IO.FS.realPath save
    let content ← IO.FS.readFile path
    let panes ← IO.ofExcept (parseSave home content)
    let panes :=
      panes.map fun pane =>
        if pane.dir.isEmpty || (System.FilePath.mk pane.dir).isAbsolute then pane
        else { pane with dir := (origin / pane.dir).toString }
    return .ok (some { path, panes := named (panes.map (preparePane content panes)) })

private structure Archive where
  path : System.FilePath
  save : System.FilePath
  modified : IO.FS.SystemTime
  byteSize : UInt64
  members : List String

private def latestSave (save : System.FilePath) : IO Bool := do
  let last := save.parent.getD "." / "last"
  try
    return (← IO.FS.realPath last) == save
  catch
  | .noFileOrDirectory .. =>
    return false
  | error =>
    throw error

private def archiveOutput (args : Array String) (limit : Nat) : IO String := do
  let pending ← IO.mkRef (none : Option (Command.Job String))
  try
    pending.set (some (← Command.start "tar" args (Command.text (some limit))))
    let output ← ended pending "pane capture archive" commandMs
    unless output.exitCode == 0 do
      throw (IO.userError s!"could not read pane capture archive: {output.stderr}")
    return output.stdout
  finally
    Command.stop pending

private def checkArchive (archive : Archive) : IO Unit := do
  let metadata ← archive.path.metadata
  unless
    metadata.type == .file && metadata.modified == archive.modified &&
      metadata.byteSize == archive.byteSize &&
      (← latestSave archive.save) do
    throw (IO.userError "pane capture archive changed; refresh the saved panes")

private def readArchive (save : System.FilePath) : IO (Option Archive) := do
  unless ← latestSave save do
    return none
  let path := save.parent.getD "." / "pane_contents.tar.gz"
  let metadata ←
    try
      path.metadata
    catch
    | .noFileOrDirectory .. =>
      return none
    | error =>
      throw error
  unless metadata.type == .file && metadata.byteSize.toNat ≤ 64 * 1024 * 1024 do
    throw (IO.userError "pane capture archive is not a file of at most 64 MiB")
  let path ← IO.FS.realPath path
  let text ← archiveOutput #["-tzf", path.toString] (1024 * 1024)
  let archive : Archive :=
    { path, save, modified := metadata.modified, byteSize := metadata.byteSize,
      members := text.splitOn "\n" |>.filter (!·.isEmpty) }
  checkArchive archive
  return some archive

private def capturedPane (archive : Option Archive) (pane : Pane) : IO (Option String) := do
  let some archive := archive | return none
  let some member := contentMember pane
    | throw (IO.userError "invalid pane capture identity")
  checkArchive archive
  match archive.members.filter (· == member) with
  | [] =>
    return none
  | [_] =>
    let text ←
      archiveOutput #["-xOzf", archive.path.toString, "--", member] Linger.Import.impl.captureLimit
    checkArchive archive
    return some text
  | _ =>
    throw (IO.userError s!"duplicate pane capture: {pane.name}")

private def recordsOf (name : String) : IO Linger.Session.Records := do
  let has := fun (path : String) => System.FilePath.pathExists path
  let only := fun (present : Bool) => if present then [name] else []
  let table ← Names.read
  return { sockets := only (← has (← Paths.socketPath name)),
           checkpoints := only (← has (← Paths.ckptPath name)),
           endings := only (← has (← Paths.recordPath name)),
           entries := only (table.any fun (entry, id) => entry == name || id == name) }

private def latest (within : Nat) : IO (Option (System.FilePath × List Pane)) := do
  let home ← Paths.home
  let data ← Paths.readPath Linger.Os.Env.xdgOf "XDG_DATA_HOME"
  let read : IO (Except String (Option (System.FilePath × List Pane))) := do
    let (origin, home) ← context home
    return (← readSave origin home data within).map (·.map fun save => (save.path, save.panes))
  match ← read.toBaseIO with
  | .ok (.ok found) =>
    return found
  | .ok (.error why) =>
    throw (IO.userError why)
  | .error error =>
    IO.eprintln s!"linger: could not read the tmux-resurrect save: {diagnostic (toString error)}"
    return none

def sourceRows (records : Linger.Session.Records) : IO (List (List (String × String))) := do
  let some (_, panes) ← latest Linger.Import.impl.listedMs | return []
  return (Linger.Display.View.byName Linger.Display.listing.before (·.name)
          (Linger.Import.impl.listed records panes)).map
      sourceRow

private def paneNamed (name : String) : IO (Option Pane) := do
  return (← latest commandMs).bind fun (_, panes) => panes.find? (·.name == name)

def sourceRow? (name : String) : IO (Option (List (String × String))) := do
  let some pane ← paneNamed name | return none
  if (← recordsOf name).holds name then
    return none
  return some (sourceRow pane)

inductive Adopted where
  | none
  | written
  | recorded

def adopt (name : String) (cmd : List String) (deadline : Nat) : IO Adopted := do
  if (← recordsOf name).holds name then
    return .none
  let some found ← latest commandMs | return .none
  let (save, panes) := found
  let some pane := panes.find? (·.name == name) | return .none
  let present ← System.FilePath.isDir pane.dir
  unless present do
    discard <| IO.ofExcept (Linger.Os.Env.resumeIn name (← Paths.home) pane.dir present)
  if cmd.isEmpty then
    discard <| Paths.pathVar "SHELL"
  let contents ← capturedPane (← readArchive save) pane
  Paths.withSessionLockBy name deadline do
      match Linger.Import.impl.adopt (← recordsOf name) pane contents with
      | none =>
        return .recorded
      | some ck =>
        if
            ←
              Os.Shell.createFile Linger.Os.Env.fileMode (← Paths.ckptPath name)
                  (Linger.Session.store.save ck) then
          return .written
        return .recorded

def dismiss (name : String) (deadline : Nat) : IO Bool := do
  if (← recordsOf name).holds name then
    return false
  let some _ ← paneNamed name | return false
  Paths.withSessionLockBy name deadline do
      let records ← recordsOf name
      if records.holds name then
        return false
      for ended in (Linger.Import.impl.dismiss records name).endings do
        unless records.endings.contains ended do
          Record.save ended (flush := true) Linger.Import.impl.dismissal
      return true

private def snapshot : IO (List (String × String)) := do
  let deadline := (← Os.Shell.monotonicMs) + Linger.Import.impl.exportMs
  let (rows, _) ← Inventory.localRows (waitMs := Linger.Import.impl.exportMs)
  rows.mapM fun row => do
      let name := (row.lookup "name").getD ""
      let dir ←
        if row.lookup "state" == some "resumable" then
          let some id ←
            Names.resolve
                name | throw (IO.userError s!"could not read checkpoint for session: {name}")
          Paths.withSessionLockBy id deadline do
              let some saved := (← Resume.readCkpt id).bind Linger.Session.store.load
                | throw (IO.userError s!"could not read checkpoint for session: {name}")
              pure saved.cwd
        else
          do
            let some pid := (row.lookup "pid").bind String.toNat?
              | throw (IO.userError s!"could not read live session: {name}")
            unless pid < UInt32.size do
              throw (IO.userError s!"invalid process id for session: {name}")
            discard <| Os.Shell.checkPid "export" pid.toUInt32
            Os.Shell.getcwdOf pid.toUInt32
      unless !dir.isEmpty && (System.FilePath.mk dir).isAbsolute do
        throw (IO.userError s!"could not read working directory for session: {name}")
      return (name, (← IO.FS.realPath dir).toString)

def readable : IO Unit := do
  discard <| Paths.pathVar "HOME"
  discard <| Paths.xdgVar "XDG_DATA_HOME"

def exportSave : IO String := do
  IO.ofExcept (renderSave (← snapshot))

end Linger.Import.Shell
