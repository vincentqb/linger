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
import Std.Async.System

public section

/-! # Linger.Import.Shell — the latest tmux-resurrect save, read in place

A tmux-resurrect save is a source linger reads and never writes: nothing here creates, moves or
deletes a file in tmux's directory. Its panes are listed while linger keeps no record of their
names (`Resurrect.listed`), an attach or a resume of one writes its checkpoint where no record is
(`Resurrect.adopt`), and a kill of one writes the end record a kill leaves (`Resurrect.dismiss`),
each decided holding the name's locks; the rest of linger then treats the name as any other. An
export writes the sessions' names and directories as a save, to standard output only. -/

namespace Linger.Import.Shell

open Linger.Session.Shell
open Linger.Import.Resurrect
open Os.Shell

/-- Resolve existing relative path components physically, retaining a missing
suffix for directories linger will create. Resolve symlinks before `..`. -/
private def resolveRelative (origin : System.FilePath) (path : String) : IO String := do
  if (System.FilePath.mk path).isAbsolute then
    return path
  let mut resolved := origin
  for part in path.splitOn "/" do
    if part.isEmpty then
      continue
    let next := resolved / part
    match ← (IO.FS.realPath next).toBaseIO with
    | .ok physical =>
      resolved := physical
    | .error (.noFileOrDirectory ..) =>
      resolved := next
    | .error error =>
      throw error
  return resolved.toString

/-- The invocation's directory and the home directory a save's `~` stands for: `home`, the value
of `HOME`, resolved from the invocation's directory, or the account's when `HOME` is unset or
empty. -/
private def context (home : Option String) : IO (System.FilePath × String) := do
  let origin ← IO.currentDir
  match home.filter (!·.isEmpty) with
  | some value =>
    return (origin, ← resolveRelative origin value)
  | none =>
    -- Read the account record directly: shell expansion of ~ with HOME absent
    -- is not portable, and getHomeDir may still observe an empty HOME.
    match (← Std.Async.System.getCurrentUser).homeDir.filter (·.isAbsolute) with
    | some home =>
      return (origin, home.toString)
    | none =>
      throw (IO.userError "could not determine the account home directory")

/-- How long each command the import runs may take, the query of a running tmux server and each
read of the capture archive: the import's `commandMs`, the hang bound (`patient`), past which the
import retires the command and says that it timed out, since a loaded host slows a command's
answer without changing it, and only a hang may change what linger reads. -/
def commandMs : Nat := Linger.Import.impl.commandMs

/-- What the command `pending` holds wrote, once it has ended, looking every 10 ms for at most
`commandMs`; past that, the error that `what` timed out. Its owner retires it either way. -/
private def ended (pending : IO.Ref (Option Command.Job)) (what : String) : IO IO.Process.Output :=
  do
  let deadline := (← Os.Shell.monotonicMs) + commandMs
  repeat
    if let some output← Command.poll pending then
      return output
    unless ← Os.Shell.nap deadline 10 do
      break
  throw (IO.userError s!"{what} timed out")

/-- Query an existing server only. A missing tmux or server leaves default discovery available.
Wait for its answer for at most `commandMs`, then force-retire the owned process group. -/
private def configuredDirectory : IO (Option String) := do
  let pending ← IO.mkRef (none : Option Command.Job)
  try
    let job ←
      try
        Command.start "tmux" #["show-options", "-gqv", "@resurrect-dir"]
      catch
      | .noFileOrDirectory .. =>
        return none
      | error =>
        throw error
    pending.set (some job)
    let output ← ended pending "tmux configuration query"
    if output.exitCode != 0 then
      return none
    let dir := (output.stdout.dropSuffix "\n").toString
    return if dir.isEmpty then none else some dir
  finally
    Command.stop pending

/-- Where the latest save is, as tmux-resurrect keeps it: `last` in tmux's effective
`@resurrect-dir`, asked of a running server without evaluating configuration files, else in the
legacy `~/.tmux/resurrect`, when that has one, else in `$XDG_DATA_HOME/tmux/resurrect`, as
`data` reads that variable (`Env.xdgOf`): an absolute one, else `~/.local/share`. Only there is it
read, and one whose bytes are not UTF-8 gives why linger refuses it. -/
private def savePath (origin : System.FilePath) (home : String) (data : Linger.Os.Env.PathRead) :
    IO (Except String System.FilePath) := do
  let path : Except String String ←
    if let some dir← configuredDirectory then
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

/-- A save as read: the physical path of its file and its panes. -/
private structure Save where
  path : System.FilePath
  panes : List Pane

/-- Read and validate the latest save, `none` when there is none, and why linger refuses an
XDG_DATA_HOME it read whose bytes are not UTF-8 (`savePath`). Relative saved directories are taken
from the invocation's directory. -/
private def readSave (origin : System.FilePath) (home : String) (data : Linger.Os.Env.PathRead) :
    IO (Except String (Option Save)) := do
  match ← savePath origin home data with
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

/-- A capture archive belongs only to the save reached by the adjacent `last`, as it stood when
it was read: its physical path, modification time, size and members. -/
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

/-- No archive extraction writes files. Both tar operations stream bounded output through an owned
process group, for at most `commandMs`, with unconditional cleanup. -/
private def archiveOutput (args : Array String) (limit : Nat) : IO String := do
  let pending ← IO.mkRef (none : Option Command.Job)
  try
    pending.set (some (← Command.startLimited "tar" args limit))
    let output ← ended pending "pane capture archive"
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

/-- What linger keeps of `name`: an entry of the names directory that names it or leads to it,
and, since with no entry a name keys its session's files itself (`Names.resolve`), its socket,
its checkpoint and its end record, each present or not. A caller that decides from it holds the
name's locks. -/
private def recordsOf (name : String) : IO Linger.Session.Records := do
  let has := fun (path : String) => System.FilePath.pathExists path
  let only := fun (present : Bool) => if present then [name] else []
  let table ← Names.load
  return { sockets := only (← has (← Paths.socketPath name)),
           checkpoints := only (← has (← Paths.ckptPath name)),
           endings := only (← has (← Paths.recordPath name)),
           entries := only (table.any fun (entry, id) => entry == name || id == name) }

/-- The latest save's file and panes, `none` when there is no save, or when it cannot be read or
does not parse, which this says on standard error: what linger does with its own sessions never
depends on a foreign save. A variable it reads for a path whose bytes are not UTF-8, HOME or
XDG_DATA_HOME where it reads that, throws why, naming it, and is never read as unset or as another
text (`Paths.pathVar`, `Paths.readPath`). -/
private def latest : IO (Option (System.FilePath × List Pane)) := do
  let home ← Paths.pathVar "HOME"
  let data ← Paths.readPath Linger.Os.Env.xdgOf "XDG_DATA_HOME"
  let read : IO (Except String (Option (System.FilePath × List Pane))) := do
    let (origin, home) ← context home
    return (← readSave origin home data).map (·.map fun save => (save.path, save.panes))
  match ← read.toBaseIO with
  | .ok (.ok found) =>
    return found
  | .ok (.error why) =>
    throw (IO.userError why)
  | .error error =>
    IO.eprintln s!"linger: could not read the tmux-resurrect save: {diagnostic (toString error)}"
    return none

/-- The listing rows of the latest save's panes that `records` does not name
(`Resurrect.listed`), in the listings' order of their names (`View.byName`, `Listings.before`),
each marked with its source (`Resurrect.sourceRow`). No save, or one that cannot be read, lists
none. -/
def sourceRows (records : Linger.Session.Records) : IO (List (List (String × String))) := do
  let some (_, panes) ← latest | return []
  return (Linger.Display.View.byName Linger.Display.listing.before (·.name)
          (Linger.Import.impl.listed records panes)).map
      sourceRow

/-- The latest save's pane named `name`, if any. -/
private def paneNamed (name : String) : IO (Option Pane) := do
  return (← latest).bind fun (_, panes) => panes.find? (·.name == name)

/-- The listing row of the latest save's pane `name`, while no record names it. -/
def sourceRow? (name : String) : IO (Option (List (String × String))) := do
  let some pane ← paneNamed name | return none
  if (← recordsOf name).holds name then
    return none
  return some (sourceRow pane)

/-- What an attach or a resume of a name did with the latest save's pane of that name. -/
inductive Adopted where
  /-- The save has no pane of the name, or a record names it, so the save was not read. -/
  | none
  /-- The pane's checkpoint was written, so the name is a saved session to resume. -/
  | written
  /-- A record named the pane by the time the name's locks were held, so nothing was written. -/
  | recorded

/-- An attach or a resume of `name`, when no record names it and the latest save has a pane of
that name: write the pane's checkpoint, with its captured contents, holding the name's locks, which
another process may hold while it reads, until `deadline`, on the monotonic clock
(`Paths.withSessionLockBy`), as `Resurrect.adopt` decides from the name's records there, and only
where no file is (`Os.Shell.createFile`), so it never replaces a record. A name a record names
reads no save. Right after it finds the pane, before it reads the archive or holds the locks, it
refuses what the daemon of the session resumed from the checkpoint would refuse, in the order that
daemon reads it and saying why as it does, so that the refusal writes nothing: where the pane's
directory is gone, a HOME that is unset or empty (`Env.resumeIn`) or whose bytes are not UTF-8,
and where the session runs its shell, `cmd` being empty, a SHELL whose bytes are not UTF-8
(`Paths.pathVar`). -/
def adopt (name : String) (cmd : List String) (deadline : Nat) : IO Adopted := do
  if (← recordsOf name).holds name then
    return .none
  let some found ← latest | return .none
  let (save, panes) := found
  let some pane := panes.find? (·.name == name) | return .none
  let present ← System.FilePath.isDir pane.dir
  unless present do
    discard <| IO.ofExcept (Linger.Os.Env.resumeIn name (← Paths.pathVar "HOME") pane.dir present)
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

/-- A kill of `name`, when no record names it and the latest save has a pane of that name: write
the end record a kill leaves (`Resurrect.dismissal`) and nothing else, holding the name's locks,
which another process may hold while it reads, until `deadline`, on the monotonic clock
(`Paths.withSessionLockBy`), as `Resurrect.dismiss` models, so the pane is not listed again.
`false`, writing nothing, when the save has no such pane or a record names it by then. -/
def dismiss (name : String) (deadline : Nat) : IO Bool := do
  if (← recordsOf name).holds name then
    return false
  let some _ ← paneNamed name | return false
  Paths.withSessionLockBy name deadline do
      let records ← recordsOf name
      if records.holds name then
        return false
      -- the end records `dismiss` adds: the name's
      for ended in (Linger.Import.impl.dismiss records name).endings do
        unless records.endings.contains ended do
          Record.save ended Linger.Import.impl.dismissal
      return true

/-- A failed live observation must not export a stale startup directory.
Checkpoint decoding supplies the cwd for resumable sessions. A live session's daemon is given the
import's `exportMs`, the hang bound (`patient`), to say where its program runs, all of them
together, since a loaded host slows its answer and never changes it; one that has not answered
by then is refused. So is a saved session's name another process holds, as an offline reader
holds it while it reads, whose locks the export tries again until then
(`Paths.withSessionLockBy`). -/
private def snapshot : IO (List (String × String)) := do
  let deadline := (← Os.Shell.monotonicMs) + Linger.Import.impl.exportMs
  let rows ← Inventory.localRows (waitMs := Linger.Import.impl.exportMs)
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

/-- Refuse, before a command that lists the latest tmux-resurrect save, as `serve` and the chooser
do, writes or draws anything, a variable the import reads for a path whose bytes are not UTF-8,
naming it: HOME, which it always reads, and an absolute XDG_DATA_HOME, which it reads where no
other save is (`latest`). -/
def readable : IO Unit := do
  discard <| Paths.pathVar "HOME"
  discard <| Paths.xdgVar "XDG_DATA_HOME"

/-- `ls --resurrect`: the local sessions' names and directories, as `ls` lists them, as the text
of a tmux-resurrect save, with one window and pane a session (`renderSave`), which the command
line writes to standard output. linger writes no file. -/
def exportSave : IO String := do
  IO.ofExcept (renderSave (← snapshot))

end Linger.Import.Shell
