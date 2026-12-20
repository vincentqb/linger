module

import Linger.Os.CoreCode.Env
import Linger.Session.CoreCode.Names
import Linger.Session.WorldCode.Paths
import Linger.Target.CoreCode.Remote
import Os.WorldCode
public import Linger.Session.CoreSpec.Names

public section

/-! # Linger.Session.Shell.Names — the names directory

The names table (`Linger.Session.Names`) on disk: `names/` in `Paths.stateDir` holds a file for
each entry, named as the session is when that name is a key, else `=` and the name in hexadecimal
(`Names.entryFile`), and holding its ID. A session whose name is its ID, as every
session an older linger started is, has no file, so nothing an older linger wrote is moved or
rewritten. A start places an entry by linking a temporary file that holds the ID, and a rename
moves one with a rename that may not replace, so neither ever replaces a name
(`Os.Place.NoReplace`): of a start and a rename onto one name, at once, exactly one places it
(`Names.call_second_fails`). A fresh ID is claimed by creating its persistent checkpoint lock the
same way, and that lock stays while a record or an entry names the ID (`Locks.release`). Renames, and the
removal of an entry whose session is gone, hold the names lock, `names/.lock`; a start needs no
lock to place an entry, since it places one only where none is. A command's load of the table
moves each entry whose name holds a bidirectional control, as an older linger left it, as a rename
would (`Names.migrate`), holding the names lock it takes at one attempt; a daemon's look at a name
reads the table as it is. A rename that replaces a session under its name, and a load's move of an
entry onto a key, sweep the files of the session it replaced (`sweepReplaced`), and a listing of
every session those of each session no name leads to (`sweep`), holding the names lock and the
session's locks. -/

namespace Linger.Session.Shell.Names

open Linger.Session.Names (Table)

/-- A session as a command reached it: the name it was asked by, and the ID that name led to
then, which keys every file of the session for the rest of the command, whatever renames
follow. -/
structure Ref where
  /-- The name, as the command was given it. -/
  name : String
  /-- The session's ID. -/
  id : String

/-- The names directory, `names/` in `Paths.stateDir`. -/
def namesDir : IO String := do
  return (← Paths.stateDir) ++ "/names"

/-- The path of `name`'s entry, its file `Names.entryFile` spells, after `Paths.ensureDir` creates
the directory; a name that is not clean text throws, and so does an entry spelled differently on a
file system that does not tell case apart (`Paths.checkSpelling`). -/
private def entryPath (name : String) : IO String := do
  let some name :=
    Linger.Target.Name.accept
      name | throw (IO.userError s!"invalid session name (use {Paths.nameRule})")
  let dir ← namesDir
  Paths.ensureDir dir
  let path := s!"{dir}/{Linger.Session.names.entryFile name}"
  Paths.checkSpelling path
  return path

/-- The names table the directory holds now, as `Session.Names.readOf` reads its files
(`Paths.namesTable`): each file that holds a name (`entryName`), as the directory spells it, and
an ID (`idOf`). A file removed while this reads is left out. It moves no entry, as a daemon's look
at a name and a message's name do not. -/
def read : IO Table := Paths.namesTable

/-- Place `src`'s file at the name `dst` as `Names.call` says `op` does, with a link or a rename
that may not replace (`Os.Place.NoReplace`): `false` when `dst` already names something, which
stays as it is. No operation places a name with a rename that replaces. -/
private def place (op : Linger.Session.Names.Op) (src dst : String) : IO Bool := do
  match Linger.Session.names.call op with
  | .link =>
    Os.Shell.linkNew src dst
  | .renameNew =>
    Os.Shell.renameNew src dst
  | .replace =>
    throw (IO.userError "linger never places a name by replacing one")

/-- Draw a fresh ID, a dot and 16 hexadecimal digits of the operating system's randomness, and
claim it by creating its persistent checkpoint lock as an entry is created (`place .create`), which
no other start can create while it stays, as it does while an entry leads to its ID; a drawn ID whose lock exists is drawn again, eight times at
most. -/
private def mint : IO String := do
  let locks := (← Paths.stateDir) ++ "/.locks"
  Paths.ensureDir locks
  let tmp := s!"{locks}/.claim-{← Os.Shell.getpid}-{(← IO.monoNanosNow)}"
  Os.Shell.writeFile Linger.Os.Env.fileMode tmp ByteArray.empty
  try
    for _ in [0:8] do
      let bytes ← IO.getRandomBytes 8
      let digits := bytes.toList.foldl (fun acc b => acc ++ hex2 b) ""
      let id := "." ++ digits
      if ← place .create tmp s!"{locks}/{id}.lock" then
        return id
    throw (IO.userError "no fresh session ID could be claimed")
  finally
    try
      IO.FS.removeFile tmp
    catch _ =>
      pure ()
where hex2 (b : UInt8) : String :=
    let digit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
    String.ofList [digit (b.toNat / 16), digit (b.toNat % 16)]

/-- Place an entry for `name` leading to `id`, linking a temporary file that holds the ID's bytes
(`entryBytes`) onto the name (`Names.call .create`): `false` when the name already has an entry,
which stays as it is. -/
def create (name id : String) : IO Bool := do
  let path ← entryPath name
  let tmp := s!"{← namesDir}/.new-{← Os.Shell.getpid}-{(← IO.monoNanosNow)}"
  Os.Shell.writeFile Linger.Os.Env.fileMode tmp
      (ByteArray.mk (Linger.Session.names.entryBytes id).toArray)
  try
    place .create tmp path
  finally
    try
      IO.FS.removeFile tmp
    catch _ =>
      pure ()

/-- Move `old`'s entry to `new` with a rename that may not replace (`Names.call .move`): `false`
when `new` already has an entry, and then both stay as they are. -/
def move (old new : String) : IO Bool := do
  place .move (← entryPath old) (← entryPath new)

/-- Remove `name`'s entry. Only under the names lock, for an entry whose session is gone. -/
def remove (name : String) : IO Unit := do
  IO.FS.removeFile (← entryPath name)

/-- Run `action` holding the names lock, `names/.lock`, which every rename and every removal of
an entry holds, tried again while another process holds it until `deadline`, on the monotonic
clock: `none`, running nothing, when another still holds it then. Its holder deletes the lock file
as it lets it go, since it names no session (`Os.Shell.unlinkHeld`), and the next holder creates it
again (`Os.Shell.flock`). -/
private def withLockBy {α : Type} (deadline : Nat) (action : IO α) : IO (Option α) := do
  let dir ← namesDir
  Paths.ensureDir dir
  let path := s!"{dir}/.lock"
  let mut fd ← Os.Shell.flock Linger.Os.Env.fileMode path
  while fd < 0 do
    unless ← Os.Shell.nap deadline 10 do
      break
    fd ← Os.Shell.flock Linger.Os.Env.fileMode path
  if fd < 0 then
    return none
  let held := fd.toUInt64.toUInt32
  try
    some <$> action
  finally
    -- the names lock names no session: its holder deletes it as it lets it go (`locks_named`)
    try
      Os.Shell.unlinkHeld held path
    finally
      Os.Shell.close held

/-- Run `action` holding the names lock (`withLockBy`); one held by another rename is tried again
for up to the directory's `lockWaitMs`, the hang bound (`patient`), since a loaded host slows the
rename that holds it and never changes what it does. -/
def withLock {α : Type} (action : IO α) : IO α := do
  match ← withLockBy ((← Os.Shell.monotonicMs) + Linger.Session.names.lockWaitMs) action with
  | some result =>
    return result
  | none =>
    throw (IO.userError "the names are being changed by another rename")

/-! ## The files no name leads to -/

/-- The files of the state directory, of its `logs` and of its `.locks`, once linger judged each
directory as it judges every one it keeps (`Paths.ensureDir`); a directory that is not there holds
none. -/
private def stateFiles : IO (List Linger.Session.Migrate.File) := do
  let state ← Paths.stateDir
  let mut files : Array Linger.Session.Migrate.File := #[]
  for sub in ["", "logs", ".locks"] do
    let dir := if sub.isEmpty then state else s!"{state}/{sub}"
    if ← System.FilePath.isDir dir then
      Paths.ensureDir dir
      for entry in ← System.FilePath.readDir dir do
        files := files.push { dir := sub, name := entry.fileName }
  return files.toList

/-- The path of the file `f` of the state directory `state`. -/
private def pathOf (state : String) (f : Linger.Session.Migrate.File) : String :=
  if f.dir.isEmpty then s!"{state}/{f.name}" else s!"{state}/{f.dir}/{f.name}"

/-- **Sweep the session ID `id`**, holding its locks, of the names table `table`, of the IDs of the
sessions a rename replaced, `replaced`, and of the files of the state directory, `files`: unless a
command holds the wait lock of one of its reports (`Os.Shell.lockHeld`), as one that began a
request of the ID does until it reads no more of it, each file the names directory's sweep says
goes (`Linger.Session.names`) but its lock files, which go as its locks are let go, once nothing
names the ID (`Locks.release`), a wait lock's holding it, as a daemon deletes one; and so do its
socket and its notification socket, on which no daemon listens while its locks are held. -/
private def sweepId (table : Table) (replaced : List String)
    (files : List Linger.Session.Migrate.File) (id : String) : IO Unit := do
  let state ← Paths.stateDir
  let mine := files.filter (·.id == some id)
  let waits := mine.filter (·.name.endsWith ".wait")
  let waited ← waits.anyM fun f => Os.Shell.lockHeld (pathOf state f)
  let gone := Linger.Session.names.sweep table (if waited then [id] else []) replaced mine
  for f in gone.filter (·.dir != ".locks") do
    let path := pathOf state f
    if waits.contains f then
      let fd ← Os.Shell.flock Linger.Os.Env.fileMode path
      if fd ≥ 0 then
        let held := fd.toUInt64.toUInt32
        try
          Os.Shell.unlinkHeld held path
        finally
          Os.Shell.close held
    else
      discard <| (IO.FS.removeFile path).toBaseIO
  unless gone.isEmpty do
    for path in [← Paths.socketPath id, ← Paths.notifyPath id] do
      discard <| (IO.FS.removeFile path).toBaseIO

/-- **Sweep the session ID `id`, which a rename or a load's move replaced under its name**, as its
caller does, holding the names lock and the ID's locks, once it placed the name or failed to: the
files of the state directory, then the names table, read in that order, and every file of the ID
goes unless a command waits for one of its reports (`sweepId`). It throws nothing: what it cannot
remove stays. -/
def sweepReplaced (id : String) : IO Unit := do
  try
    let files ← stateFiles
    sweepId (← read) [id] files id
  catch _ =>
    pure ()

/-- **Sweep the files no name leads to**, as a listing of every session does: the files of the
state directory and then the names table, read in that order holding the names lock, so that a
start that places the entry of the fresh ID it claimed, as it does before it writes any other file
of the ID, leaves the ID named, or its claim lock alone listed, which the release of the ID's locks
keeps while an entry leads to it (`Locks.release`); and then, once `between` ran, each ID that no
name leads to and no other process holds a lock of, taken at one attempt each, loses its files
(`sweepId`). It takes the names lock at one attempt, and only where a first look without it finds a
file to sweep, so that it never waits for a rename. It throws nothing and tells nothing, since no
name leads to what it removes. -/
def sweep (between : IO Unit := pure ()) : IO Unit := do
  try
    if (Linger.Session.names.sweep (← read) [] [] (← stateFiles)).isEmpty then
      return
    discard <|
        withLockBy (← Os.Shell.monotonicMs) do
          let files ← stateFiles
          let table ← read
          between
          for id in ((Linger.Session.names.sweep table [] [] files).filterMap (·.id)).eraseDups do
            discard <| (Paths.withSessionLock id (sweepId table [] files id)).toBaseIO
  catch _ =>
    pure ()

/-- The IDs some session's files have now: a socket, live or stale, a checkpoint or an end record,
once each. -/
private def filedIds : IO (List String) := do
  let listed := (← Paths.listSocketNames) ++ (← Paths.listCkptNames) ++ (← Paths.listRecordNames)
  return (listed.map (·.name)).eraseDups

/-- Move the entry `old` of the table `table` to `new`, as a rename moves one, with a rename that
may not replace (`move`); onto a key that leads to the ID it is, holding that ID's locks, at one
attempt, while no session's files have it, so that no start takes the name meanwhile
(`Paths.withSessionLockBy`), and then sweeping what files that ID has, which no name leads to once
the entry has the key (`sweepReplaced`): `false` when it moves nothing. -/
private def migrateOne (table : Table) (old new : String) : IO Bool := do
  try
    if Linger.Session.names.resolve table new == some new then
      Paths.withSessionLockBy new (← Os.Shell.monotonicMs) do
          if (← filedIds).contains new then
            return false
          let moved ← move old new
          if moved then
            sweepReplaced new
          return moved
    else
      move old new
  catch _ =>
    return false

/-- **Move the entries the migration renames**, of the table `table` the directory held as the
names lock was taken, which the caller holds: each entry whose name holds a bidirectional control
moves to the name `Names.migrate` gives it, of the IDs some session's files have (`filedIds`), in
the table's order (`migrateOne`). It stops at the first entry it cannot move, which a later load
moves. -/
private def migrateHeld (table : Table) : IO Unit := do
  let after := Linger.Session.names.migrate (← filedIds) table
  for (entry, moved) in table.zip after do
    if entry.1 != moved.1 then
      unless ← migrateOne table entry.1 moved.1 do
        return

/-- **The names table a command loads**: the one the directory holds (`read`), once each entry
whose name holds a bidirectional control, as an older linger left it, has moved as the migration
says (`migrateHeld`), holding the names lock, which the load takes at one attempt, so that it never
waits for a rename: when another process holds it, the load leaves the names as they are, and a
later one moves them. -/
def load : IO Table := do
  let table ← read
  unless table.any (Linger.Session.Names.holdsBidi ·.1) do
    return table
  match
    ←
      withLockBy (← Os.Shell.monotonicMs)
          (do
            migrateHeld (← read)) with
  | some () =>
    read
  | none =>
    return table

/-- `load` for a rename, which holds the names lock already, and moves the entries holding it. -/
def loadHeld : IO Table := do
  let table ← read
  unless table.any (Linger.Session.Names.holdsBidi ·.1) do
    return table
  migrateHeld table
  read

/-- The ID `name` leads to now (`Names.resolve`), in the table a command loads (`load`). -/
def resolve (name : String) : IO (Option String) := do
  return Linger.Session.names.resolve (← load) name

/-- The ID `name` leads to now (`Names.resolve`), in the table as the directory holds it (`read`):
a daemon's look at the name it was started under, which moves no entry. -/
def leadsTo (name : String) : IO (Option String) := do
  return Linger.Session.names.resolve (← read) name

/-- The session `name` leads to now, or `none`. -/
def find (name : String) : IO (Option Ref) := do
  return (← resolve name).map ({ name, id := · })

/-- The name the session with ID `id` shows now (`Names.nameOf`), in the table as the directory
holds it (`read`). -/
def nameOf (id : String) : IO (Option String) := do
  return Linger.Session.names.nameOf (← read) id

/-- The name to say in a message about the session with ID `id`: the name it shows, or `?` when
linger cannot tell the name, because no name leads to the ID or the names table cannot be read,
since an ID is never shown as a name. Every use is a diagnostic, so it throws nothing: a names
table that cannot be read changes what a message says, and nothing that is done. -/
def said (id : String) : IO String := do
  try
    return (← nameOf id).getD "?"
  catch _ =>
    return "?"

/-- The ID a new session under `name` takes: the one `name` leads to (`Names.resolve`), or, when
it leads nowhere because a renamed session holds the name's own ID, a fresh one (`mint`), given
an entry (`create`, `Names.claim_fresh`). A start or a rename that places the name first wins,
and then the name leads to that one's session. -/
def claim (name : String) : IO Ref := do
  let table ← load
  if let some id := Linger.Session.names.resolve table name then
    return { name, id }
  let id ← mint
  if ← create name id then
    -- the entry placed, the name leads where `Names.claim` says: to the fresh ID (`claim_fresh`)
    if let some id :=
        Linger.Session.names.resolve (Linger.Session.names.claim table name id) name then
      return { name, id }
  match ← resolve name with
  | some other =>
    return { name, id := other }
  | none =>
    throw (IO.userError s!"session '{name}' could not be given an ID")

end Linger.Session.Shell.Names
