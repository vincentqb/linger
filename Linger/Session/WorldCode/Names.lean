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
same way, held from before its file has the ID's name until the command begins a request of the
ID, and that lock stays while a record or an entry names the ID (`Locks.release`). Renames, and the
removal of an entry whose session is gone, hold the names lock, `names/.lock`; a start needs no
lock to place an entry, since it places one only where none is. A command's load of the table
moves each entry whose name holds a bidirectional control, as an older linger left it, as a rename
would (`Names.migrate`), holding the names lock it takes at one attempt; a daemon's look at a name
reads the table as it is. A rename that replaces a session under its name, and a load's move of an
entry onto a key, sweep the files of the session it replaced (`sweepReplaced`), and a listing of
every session those of each session no name leads to (`sweep`), holding the names lock and the
session's locks. A listing of every session also prunes the entries of the sessions that are not
there (`prune`), and a request that started nothing drops its ID's (`dropOwn`), as the names
directory's prune says (`entries_recorded`), holding the same locks. -/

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
  /-- The claim of a fresh ID: the descriptor by which the command that drew it holds its
  checkpoint lock, from before the ID's entry is placed until the command begins a request of
  the ID, whose wait lock holds the ID from then on, or begins none (`Ref.letGo`), so that no prune
  takes the entry meanwhile; `none` once let go, and for an ID the name led to. -/
  claim : Option (IO.Ref (Option UInt32)) := none

/-- Let go of the claim of the fresh ID `s` holds, if it still holds it: `true` when it did. -/
def Ref.letGo (s : Ref) : IO Bool := do
  let some claim := s.claim | return false
  let some fd ← claim.get | return false
  claim.set none
  Os.Shell.close fd
  return true

/-- Whether `s` still holds the claim of its fresh ID (`Ref.letGo`): no other process then holds
the ID's checkpoint lock, which the claim is and which every holder of the session's files holds,
so that this process reads them as one holding the ID's locks does. -/
def Ref.holdsClaim (s : Ref) : IO Bool := do
  let some claim := s.claim | return false
  return (← claim.get).isSome

/-- The names directory, `names/` in `Paths.stateDir`. -/
def namesDir : IO String := do
  return (← Paths.stateDir) ++ "/names"

/-- The path of `name`'s entry, its file `Names.entryFile` spells, after `Paths.ensureDir` creates
the directory, which, where this made it, the state directory then keeps through a crash once
flushed, as `Names.flushes` says of a directory's change (`Os.Shell.fsyncPath`); a name that is not
clean text throws, and so does an entry spelled differently on a file system that does not tell
case apart (`Paths.checkSpelling`). -/
private def entryPath (name : String) : IO String := do
  let some name :=
    Linger.Target.Name.accept
      name | throw (IO.userError s!"invalid session name (use {Paths.nameRule})")
  let dir ← namesDir
  let made := (← Os.Shell.lookFound dir) matches .missing
  Paths.ensureDir dir
  if made && Linger.Session.names.flushes.directory then
    discard <| Os.Shell.fsyncPath (← Paths.stateDir) (directory := true)
  let path := s!"{dir}/{Linger.Session.names.entryFile name}"
  Paths.checkSpelling path
  return path

/-- The names table the directory holds now, as `Session.Names.readOf` reads its files
(`Paths.namesTable`): each file that holds a name (`entryName`), as the directory spells it, and
an ID (`idOf`). A file removed while this reads is left out. It moves no entry, as a daemon's look
at a name and a message's name do not. -/
def read : IO Table := Paths.namesTable

/-- What a read of the names directory finds now, each entry's file and what a read of its bytes
found (`Paths.namesRead`), which a sweep, a prune and a command's look at a name read. -/
def readAll : IO Linger.Session.Names.Read := Paths.namesRead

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
no other start can create while it stays, as it does while an entry leads to its ID; a drawn ID
whose lock exists is drawn again, eight times at most. The lock is held from before its file has
the ID's name, by the descriptor this returns with the ID, so that a prune, which takes an ID's
locks at one attempt, finds the claim held (`prune`). -/
private def mint : IO (String × UInt32) := do
  let locks := (← Paths.stateDir) ++ "/.locks"
  Paths.ensureDir locks
  let tmp := s!"{locks}/.claim-{← Os.Shell.getpid}-{(← IO.monoNanosNow)}"
  let fd ← Os.Shell.flock Linger.Os.Env.fileMode tmp
  if fd < 0 then
    throw (IO.userError s!"another process holds the claim {tmp}")
  let held := fd.toUInt64.toUInt32
  try
    for _ in [0:8] do
      let bytes ← IO.getRandomBytes 8
      let digits := bytes.toList.foldl (fun acc b => acc ++ hex2 b) ""
      let id := "." ++ digits
      if ← place .create tmp s!"{locks}/{id}.lock" then
        return (id, held)
    throw (IO.userError "no fresh session ID could be claimed")
  catch err =>
    Os.Shell.close held
    throw err
  finally
    try
      IO.FS.removeFile tmp
    catch _ =>
      pure ()
where hex2 (b : UInt8) : String :=
    let digit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
    String.ofList [digit (b.toNat / 16), digit (b.toNat % 16)]

/-- Whether a change of an entry flushes the file it places to the device before it places it, as
`Names.flushes` says. -/
private def flushesFile :
    Bool := match Linger.Session.names.flushes with
  | ⟨placed, _⟩ => placed

/-- Flush the names directory, as each change of an entry does once it returned, where
`Names.flushes` says so, so that the directory keeps the change through a crash
(`Os.Place.Durable`, `entries_durable`). -/
private def flushNames : IO Unit := do
  if Linger.Session.names.flushes.directory then
    discard <| Os.Shell.fsyncPath (← namesDir) (directory := true)

/-- Place an entry for `name` leading to `id`, linking a temporary file that holds the ID's bytes
(`entryBytes`) onto the name (`Names.call .create`), the bytes flushed to the device before and the
names directory after, as `Names.flushes` says, so that a crash leaves no entry or this one, never
one that holds no ID (`entries_durable`): `false` when the name already has an entry, which stays
as it is. -/
def create (name id : String) : IO Bool := do
  let path ← entryPath name
  let tmp := s!"{← namesDir}/.new-{← Os.Shell.getpid}-{(← IO.monoNanosNow)}"
  Os.Shell.writeFile Linger.Os.Env.fileMode tmp
      (ByteArray.mk (Linger.Session.names.entryBytes id).toArray) (fresh := true)
  let placed ←
    try
      if flushesFile then
        discard <| Os.Shell.fsyncPath tmp
      place .create tmp path
    finally
      try
        IO.FS.removeFile tmp
      catch _ =>
        pure ()
  if placed then
    flushNames
  return placed

/-- Move `old`'s entry to `new` with a rename that may not replace (`Names.call .move`), its bytes
flushed to the device before, as an older linger's may never have been, and the names directory
after, as `Names.flushes` says: `false` when `new` already has an entry, and then both stay as they
are. -/
def move (old new : String) : IO Bool := do
  let src ← entryPath old
  let dst ← entryPath new
  if flushesFile then
    discard <| Os.Shell.fsyncPath src
  let moved ← place .move src dst
  if moved then
    flushNames
  return moved

/-- Remove `name`'s entry, and then flush the names directory, as `Names.flushes` says. Only under
the names lock, for an entry whose session is gone. -/
def remove (name : String) : IO Unit := do
  IO.FS.removeFile (← entryPath name)
  flushNames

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

/-- What the listings of the state directory find now (`Os.Shell.listFound`): its top, its `logs`
and its `.locks`, each judged as linger judges every directory it keeps (`Paths.ensureDir`) once a
look found it there, no directory only where the system says that none is there, which this does
not make (`Os.Shell.lookFound`), and why a look or a listing failed otherwise. -/
private def stateListing : IO Linger.Session.Names.Listing := do
  let state ← Paths.stateDir
  ["", "logs", ".locks"].mapM fun sub => do
      let dir := if sub.isEmpty then state else s!"{state}/{sub}"
      match ← Os.Shell.lookFound dir with
      | .found () =>
        Paths.ensureDir dir
        return (sub, ← Os.Shell.listFound dir)
      | .missing =>
        return (sub, .missing)
      | .failed why =>
        return (sub, .failed why)

/-- The files the listings `listing` of the state directory found, none of a listing that found no
directory or failed. -/
private def filesIn (listing : Linger.Session.Names.Listing) : List Linger.Session.Migrate.File :=
  listing.flatMap fun (dir, found) =>
    match found with
    | .found names => names.map fun name => { dir, name }
    | _ => []

/-- The listings `listing` of the state directory, of the files of the session ID `id` alone: each
listing that found its directory's files keeps those of the ID (`Migrate.File.id`), and one that
found no directory or failed stays as it is, so that what is read of the ID reads its failure
too. -/
private def listingFor (listing : Linger.Session.Names.Listing) (id : String) :
    Linger.Session.Names.Listing :=
  listing.map fun (dir, found) =>
    (dir,
      match found with
      | .found names =>
        .found
          (names.filter fun name => ({ dir, name } : Linger.Session.Migrate.File).id == some id)
      | found => found)

/-- What a read of the names directory found, of a names table: each entry in the file
`entryFile` gives its name, holding the bytes of its ID. -/
private def foundOf (t : Table) : Linger.Session.Names.Read :=
  .found
    (t.map fun e =>
      (Linger.Session.names.entryFile e.1, .found (Linger.Session.names.entryBytes e.2)))

/-- The path of the file `f` of the state directory `state`. -/
private def pathOf (state : String) (f : Linger.Session.Migrate.File) : String :=
  if f.dir.isEmpty then s!"{state}/{f.name}" else s!"{state}/{f.dir}/{f.name}"

/-- Whether a process holds the lock `flock` takes of the file at `path` (`Os.Shell.lockHeld`), a
probe that fails counting as one that found it held, so that nothing goes for a holder a probe
could not rule out. -/
private def probedHeld (path : String) : IO Bool := do
  try
    Os.Shell.lockHeld path
  catch _ =>
    return true

/-- **Sweep the session ID `id`**, holding its locks, of what a read of the names directory found,
`read`, of the IDs of the sessions a rename replaced, `replaced`, and of what the listings of the
state directory found, `listing`: unless a command holds the wait lock of one of its reports
(`Os.Shell.lockHeld`), as one that began a request of the ID does until it reads no more of it, a
probe that fails counting as one held (`probedHeld`), each file the names directory's sweep says
goes (`Linger.Session.names`), none where either read is not whole, but its lock files, which go
as its locks are let go, once nothing names the ID (`Locks.release`), a wait lock's holding it, as
a daemon deletes one; and so do its socket and its notification socket, but only where the look
proves that nothing listens there (`Paths.unheardAt`). Holding the ID's locks proves nothing of
the sockets: a daemon of another state directory that shares this runtime directory listens on the
same socket, and once a cleaner took the socket's lock file from its path, this process locks a
new file there while that daemon still holds the old one. -/
private def sweepId (read : Linger.Session.Names.Read) (replaced : List String)
    (listing : Linger.Session.Names.Listing) (id : String) : IO Unit := do
  let state ← Paths.stateDir
  let mine := listingFor listing id
  let waits := (filesIn mine).filter (·.name.endsWith ".wait")
  let waited ← waits.anyM fun f => probedHeld (pathOf state f)
  let gone := Linger.Session.names.sweep read (if waited then [id] else []) replaced mine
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
    if ← Paths.unheardAt id then
      for path in [← Paths.socketPath id, ← Paths.notifyPath id] do
        discard <| (IO.FS.removeFile path).toBaseIO

/-- **Sweep the session ID `id`, which a rename or a load's move replaced under its name**, as its
caller does, holding the names lock and the ID's locks, once it placed the name or failed to: the
listings of the state directory, then the names directory, read in that order, and every file of
the ID goes unless a command waits for one of its reports, and none unless both reads are whole
(`sweepId`). It throws nothing: what it cannot remove stays. -/
def sweepReplaced (id : String) : IO Unit := do
  try
    let listing ← stateListing
    sweepId (← readAll) [id] listing id
  catch _ =>
    pure ()

/-- Whether a command waits for a request of the session ID `id`, of what the listings of the
state directory found, `listing`: it holds the wait lock of one of the ID's reports
(`Os.Shell.lockHeld`), as one that began a request of the ID does until it reads no more of it, a
probe that fails counting as one held (`probedHeld`). -/
private def waitedFor (listing : Linger.Session.Names.Listing) (id : String) : IO Bool := do
  let state ← Paths.stateDir
  ((filesIn listing).filter fun f => f.id == some id && f.name.endsWith ".wait").anyM fun f =>
      probedHeld (pathOf state f)

/-- What a sweep tells of what it read (`sweep`): the sessions whose records it keeps though no
name leads to them, and the entries of the names directory it found but could not read. -/
structure Told where
  /-- The IDs of the sessions whose records the sweep keeps though no name leads to them
  (`Names.orphaned`), of which no live process holds a lock, as a probe that creates nothing finds
  (`probedHeld`), and no command waits for a report (`waitedFor`). -/
  orphans : List String := []
  /-- The entries of the names directory the sweep's read found but could not read, each name and
  why (`Names.unreadOf`). -/
  unread : List (String × Linger.Session.Names.Unread) := []

/-- **Sweep the files no name leads to**, as a listing of every session does: the listings of the
state directory and then the names directory, read in that order holding the names lock, so that a
start that places the entry of the fresh ID it claimed, as it does before it writes any other file
of the ID, leaves the ID named, or its claim lock alone listed, which the release of the ID's locks
keeps while an entry leads to it (`Locks.release`); and then, once `between` ran, each ID that no
name leads to and no other process holds a lock of, taken at one attempt each, loses its files
(`sweepId`), but an orphan whose records are there, which keeps every file, and nothing at all
unless both reads are whole (`records_named`). It takes the names lock at one attempt, and only
where a first look without it, read in the same order, finds a file to sweep, so that it never
waits for a rename. It throws nothing, and tells what the names directory says of its first look
(`Told`): each orphan whose records it keeps, of those of which no live process holds a lock, as a
probe that creates nothing finds (`probedHeld`), and no command waits for a report (`waitedFor`),
so that it tells none a live process holds, and each entry the read found but could not read
(`Linger.Session.names`, `unread_refused`). -/
def sweep (between : IO Unit := pure ()) : IO Told := do
  try
    let listing ← stateListing
    let read ← readAll
    unless (Linger.Session.names.sweep read [] [] listing).isEmpty do
      discard <|
          withLockBy (← Os.Shell.monotonicMs) do
            let listing ← stateListing
            let read ← readAll
            between
            for id in
              ((Linger.Session.names.sweep read [] [] listing).filterMap (·.id)).eraseDups do
              discard <| (Paths.withSessionLock id (sweepId read [] listing id)).toBaseIO
    let mut orphans := []
    for id in Linger.Session.names.orphans read [] [] listing do
      let locks := [← Paths.lockPath id, ← Paths.stateLockPath id]
      unless (← locks.anyM probedHeld) || (← waitedFor listing id) do
        orphans := orphans ++ [id]
    return { orphans, unread := Linger.Session.names.unread read }
  catch _ =>
    return {}

/-! ## The names no session holds -/

/-- Whether the session with ID `id` is there, of the IDs a live process holds a lock of (`held`)
and of what the listings of the state directory found (`listing`), as the names directory's prune
asks of an entry that leads to it: one it keeps of a table of such an entry alone, as it keeps
every entry where a listing is not whole (`Linger.Session.names`, `entries_recorded`). -/
private def thereOf (held : List String) (listing : Linger.Session.Names.Listing) (id : String) :
    Bool := (Linger.Session.names.prune (foundOf [("x", id)]) held listing).isEmpty

/-- **Prune the session ID `id`**, as its caller does holding the names lock and the ID's locks: of
the listings of the state directory and then the names directory, read in that order, each entry
that leads to the ID goes unless its session is there, as the names directory's prune says
(`Linger.Session.names`), none unless both reads are whole, a command that waits for one of its
reports counting as a holder (`waitedFor`); and then, once an entry went, or `own`, for the ID of a
request that started nothing, every file of the ID goes, as a rename's replaced one's do
(`sweepId`), unless its session is there (`thereOf`). -/
private def pruneId (id : String) (own : Bool) : IO Unit := do
  let listing ← stateListing
  let read ← readAll
  let held := if ← waitedFor listing id then [id] else []
  let gone := (Linger.Session.names.prune read held listing).filter (·.2 == id)
  for e in gone do
    remove e.1
  if (own || !gone.isEmpty) && !thereOf held listing id then
    let listing ← stateListing
    sweepId (← readAll) [id] listing id

/-- **Prune the names no session holds**, as a listing of every session does: each entry whose
session is not there goes, and then its ID's files (`pruneId`), holding the names lock, taken at
one attempt, and each such ID's locks, taken at one attempt, so that a session whose daemon holds
its ID keeps its name, as does one whose request a command waits for, and a start of a fresh ID,
which holds the ID's claim from before it placed the entry until its wait lock holds the ID
(`claim`, `recheck`), and nothing goes unless the read of the names directory and the listings of
the state directory are whole (`entries_recorded`). It takes the names lock only where a first look
without it finds an entry whose ID has neither a checkpoint nor an end record, so that it never
waits for a rename. It throws nothing and tells nothing, since no session holds what it removes. -/
def prune : IO Unit := do
  try
    let unrecorded (read : Linger.Session.Names.Read) (listing : Linger.Session.Names.Listing) :
      List String := ((Linger.Session.names.prune read [] listing).map (·.2)).eraseDups
    if (unrecorded (← readAll) (← stateListing)).isEmpty then
      return
    discard <|
        withLockBy (← Os.Shell.monotonicMs) do
          let read ← readAll
          for id in unrecorded read (← stateListing) do
            discard <| (Paths.withSessionLock id (pruneId id false)).toBaseIO
  catch _ =>
    pure ()

/-- **Drop the session ID `id` of a request that started nothing**, as the request's daemon does
once the command that asked took its report or its ticket, so that the command told how the request
ended, and as that command does once that daemon ended without telling it (`Process.keeps`):
holding the names lock, tried again while a rename holds it for up to the directory's
`lockWaitMs`, and the ID's locks, taken at one attempt, so that a start that took the ID since
keeps it, the ID loses its entries and its files unless its session is there (`pruneId`). It throws
nothing: what it cannot remove stays, for a listing's prune. -/
def dropOwn (id : String) : IO Unit := do
  try
    discard <|
        withLockBy ((← Os.Shell.monotonicMs) + Linger.Session.names.lockWaitMs) do
          discard <| (Paths.withSessionLock id (pruneId id true)).toBaseIO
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

/-- Where `name` leads now, or why a read of the names directory tells nothing of it
(`Names.lookup`, `unread_refused`), as the directory holds it once a command's load moved what it
moves (`load`). -/
def lookup (name : String) : IO Linger.Session.Names.Lookup := do
  discard load
  return Linger.Session.names.lookup (← readAll) name

/-- The session `name` leads to now, `none` for none, or why a read of the names directory tells
nothing of it, which a command that names it refuses (`lookup`). -/
def find (name : String) : IO (Except Linger.Session.Names.Unread (Option Ref)) := do
  match ← lookup name with
  | .leads id =>
    return .ok (id.map ({ name, id := · }))
  | .unread why =>
    return .error why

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

/-- Let go of the claim of the fresh ID `id`, held as `fd`, that no entry was placed for: its lock
file goes, holding it, since nothing names the ID. It throws nothing. -/
private def dropClaim (id : String) (fd : UInt32) : IO Unit := do
  try
    Os.Shell.unlinkHeld fd (← Paths.stateLockPath id)
  catch _ =>
    pure ()
  Os.Shell.close fd

/-- The ID a new session under `name` takes: the one `name` leads to (`Names.resolve`), or, when
it leads nowhere because a renamed session holds the name's own ID, a fresh one (`mint`), given
an entry (`create`, `Names.claim_fresh`), whose claim the reference holds until the command begins
a request of the ID (`Ref.letGo`); a name a read of the names directory tells nothing of throws,
claiming nothing (`lookup`). A start or a rename that places the name first wins, and then
the name leads to that one's session, and the fresh ID's claim goes (`dropClaim`). -/
def claim (name : String) : IO Ref := do
  let table ← load
  -- a name a read tells nothing of gets no ID: a fresh one would start a session over it
  if let .unread _ := Linger.Session.names.lookup (← readAll) name then
    throw
        (IO.userError s!"session '{name}': its names entry could not be read, so it stays as it is")
  if let some id := Linger.Session.names.resolve table name then
    return { name, id }
  let (id, held) ← mint
  let placed ←
    try
      create name id
    catch err =>
      dropClaim id held
      throw err
  if placed then
    -- the entry placed, the name leads where `Names.claim` says: to the fresh ID (`claim_fresh`)
    if let some id :=
        Linger.Session.names.resolve (Linger.Session.names.claim table name id) name then
      return { name, id, claim := some (← IO.mkRef (some held)) }
  dropClaim id held
  match ← resolve name with
  | some other =>
    return { name, id := other }
  | none =>
    throw (IO.userError s!"session '{name}' could not be given an ID")

/-- **Whether `name` leads to the ID `id`**, a request's, as a command looks again once it holds
the request's wait lock and as the request's daemon looks holding the ID's locks: in the table as
the directory holds it (`read`), with the entry for the name placed again where it leads nowhere
and no entry leads to the ID, as a prune leaves the name of a request it found no process holding
(`prune`), which then leads to the ID as a claim that drew it would have it (`claim`). A rename
since gave the name, or the ID, to another session, which keeps it. -/
def reclaim (name id : String) : IO Bool := do
  let table ← read
  if Linger.Session.names.resolve table name == some id then
    return true
  if (Linger.Session.names.resolve table name).isNone && !table.any (·.2 == id) then
    discard <| create name id
  return (← leadsTo name) == some id

/-- **Look at the name of `s` again**, as a command does once it holds the wait lock of a request
of its ID, which keeps any prune from taking the ID from then on: holding the names lock, which
every prune holds, so that none runs meanwhile, the name leads to the ID, placed again where a
prune that ran before took its entry (`reclaim`), and then the claim of a fresh ID goes
(`Ref.letGo`), the wait lock holding it. It throws nothing: the request's daemon looks again. -/
def recheck (s : Ref) : IO Unit := do
  try
    discard <| (withLock (reclaim s.name s.id)).toBaseIO
  finally
    discard <| s.letGo

end Linger.Session.Shell.Names
