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
ID, and that lock stays while a record or an entry names the ID (`Locks.release`). Each session's
name record, `<id>.name` beside its checkpoint, carries the name that leads to it
(`Names.NameRecord`): a start that gives its name a fresh ID writes it before it places the entry,
a rename once it placed its name, and a listing's sweep each record that carries another name or
none, each replacing the record whole (`writeRecord`). A command reads a key no entry has as
leading to its own session only where that session's record lets it (`lookup`, `unread_refused`),
and a listing shows a session by such a key only there (`shownOf`). Renames, and the removal of an
entry whose session is gone, hold the names lock, `names/.lock`; a start needs no lock to place an
entry, since it places one only where none is. A command's load of the table moves each entry
whose name holds a bidirectional control, as an older linger left it, as a rename would
(`Names.migrate`), holding the names lock it takes at one attempt; a daemon's look at a name reads
the table as it is. A rename that replaces a session under its name makes the steps the names
directory says (`replace`, `replaced_gone`), and a load's move of an entry onto a key sweeps the
files of the session it replaced (`sweepReplaced`). A listing of every session, once it gave its
rows, makes every write its sweep plans in one hold of the names lock (`sweep`): the entries that
give each orphan whose records are there the name they carry back, the name records, and the
removal of the files of each session no name leads to, holding the session's locks. It also prunes
the entries of the sessions that are not there (`prune`), and a request that started nothing drops
its ID's (`dropOwn`), as the names directory's prune says (`entries_recorded`), holding the same
locks. -/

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

/-- What a read found, its bytes as the names directory reads them. -/
private def bytesOf : Os.Found ByteArray → Os.Found (List UInt8)
  | .found bytes => .found bytes.data.toList
  | .missing => .missing
  | .failed why => .failed why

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

/-! ## Name records -/

/-- What a read of the name record of the session with ID `id`, `<id>.name` in `Paths.stateDir`,
finds now (`Os.Shell.readFound`): its bytes, no record only where the system says that none is
there, or why the read failed. An ID that is no key throws (`Paths.namePath`). -/
def recordOf (id : String) : IO (Os.Found (List UInt8)) := do
  return bytesOf (← Os.Shell.readFound (← Paths.namePath id))

/-- **Write the name record of the session with ID `id`, carrying `name`** (`Names.recordBytes`), as
`Names.recordCall` says a record is placed: whole, through a temporary sibling of this writer's
own, which it renames over the record, the sibling flushed to the device before and the state
directory after (`Os.Shell.replaceFresh`), as `Names.flushes` says of each write of a record, so
that no reader finds part of one and a crash once this returned leaves the name it carries
(`entries_durable`). A failure throws and leaves the record as it was. -/
def writeRecord (id name : String) : IO Unit := do
  match Linger.Session.names.recordCall with
  | .replace =>
    Os.Shell.replaceFresh Linger.Os.Env.fileMode (← Paths.namePath id)
        (ByteArray.mk (Linger.Session.names.recordBytes name).toArray)
  | _ =>
    throw (IO.userError "linger places a name record only by replacing it whole")

/-- **Where `name` leads in what a read of the names directory found** (`read`), or why the read
tells nothing of it (`Names.lookup`, `unread_refused`): the name record of the session whose ID is
the name is read (`recordOf`) only where the entries the read could read lead the name to that ID
by its key (`Session.Names.readable`), as only there does the names directory's `lookup` read
it. -/
def lookupRead (read : Linger.Session.Names.Read) (name : String) :
    IO Linger.Session.Names.Lookup := do
  let record ←
    if
        Linger.Session.names.resolve (Linger.Session.Names.readable Linger.Session.names read)
            name ==
          some name then
      recordOf name
    else
      pure .missing
  return Linger.Session.names.lookup read record name

/-- The name a listing shows the session with ID `id` by, of the names table it read (`t`), as a
command reads the name (`Names.shows`, `unread_refused`): the name an entry leads to it by, or its
key, where the read of its name record, `record`, which runs only then, lets the key lead to it,
carrying no name or the key; none for a key whose record carries another name or tells nothing,
and none for an ID no name leads to. -/
def shownOf (t : Table) (id : String) (record : IO (Os.Found (List UInt8))) : IO (Option String) :=
  do
  let found ←
    if t.any (·.2 == id) || (Linger.Session.names.nameOf t id).isNone then
      pure .missing
    else
      record
  return Linger.Session.names.shows t found id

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

/-- The files `files` of the state directory but the checkpoint lock file of the key `key`,
`.locks/<key>.lock`, which this process holds as it reads them, so that what it reads of the key is
what was there before it took the key's locks. -/
private def besides (key : String) (files : List Linger.Session.Migrate.File) :
    List Linger.Session.Migrate.File :=
  files.filter (· != { dir := ".locks", name := key ++ ".lock" })

/-- What a read of the names directory found, of a names table: each entry in the file
`entryFile` gives its name, holding the bytes of its ID. -/
private def foundOf (t : Table) : Linger.Session.Names.Read :=
  .found
    (t.map fun e =>
      (Linger.Session.names.entryFile e.1, .found (Linger.Session.names.entryBytes e.2)))

/-- The path of the file `f` of the state directory `state`. -/
private def pathOf (state : String) (f : Linger.Session.Migrate.File) : String :=
  if f.dir.isEmpty then s!"{state}/{f.name}" else s!"{state}/{f.dir}/{f.name}"

/-- What a sweep reads of the bytes of the files the listings `listing` of the state directory
found (`Names.Contents`): each name record at its top, `<id>.name`, and each end record there,
`<id>.end`, of an ID whose checkpoint the top does not hold, as only those say whether a session's
key leads to it and whether it holds only a dismissal (`Names.carriedIn`, `Names.dismissedOnly`),
each with what a read of its bytes found (`Os.Shell.readFound`): its bytes, nothing for one that
went as it was read, or why the read failed. -/
private def contentsOf (listing : Linger.Session.Names.Listing) :
    IO Linger.Session.Names.Contents := do
  let state ← Paths.stateDir
  let top := (filesIn listing).filter (·.dir.isEmpty)
  top.filterMapM fun f => do
      let some id := f.id | return none
      let ckpt : Linger.Session.Migrate.File := { dir := "", name := id ++ ".ckpt" }
      unless f.name == id ++ ".name" || (f.name == id ++ ".end" && !top.contains ckpt) do
        return none
      return some (f, bytesOf (← Os.Shell.readFound (pathOf state f)))

/-- **What a sweep reads at once** (`Names.Reads`): the listings of the state directory first
(`stateListing`), then the names directory (`readAll`), and then the bytes of the name records and
end records the listings found (`contentsOf`), so that a start, which places the entry of the
fresh ID it claimed before its daemon writes the ID's checkpoint or end record, leaves the ID
named, or no record of it listed. -/
private def readsNow : IO Linger.Session.Names.Reads := do
  let listing ← stateListing
  let read ← readAll
  return { read, listing, contents := ← contentsOf listing }

/-- The files the listings of the state directory find now (`stateListing`, `Names.filesOf`),
`none` where they are not whole. -/
private def filesNow : IO (Option (List Linger.Session.Migrate.File)) := do
  return (Linger.Session.Names.filesOf (← stateListing)).toOption

/-- Whether a process holds the lock `flock` takes of the file at `path` (`Os.Shell.lockHeld`), a
probe that fails counting as one that found it held, so that nothing goes for a holder a probe
could not rule out. -/
private def probedHeld (path : String) : IO Bool := do
  try
    Os.Shell.lockHeld path
  catch _ =>
    return true

/-- **Remove the files `gone` of the session ID `id`**, as its caller does holding the ID's locks:
nothing where a command holds the wait lock of one of its reports (`Os.Shell.lockHeld`), as one that
began a request of the ID does until it reads no more of it, a probe that fails counting as one held
(`probedHeld`), which gives way to that command (`Names.Outcome.yielded`); and otherwise each of the
files but its lock files, which go as its locks are let go, once nothing names the ID
(`Locks.release`), a wait lock's holding it, as a daemon deletes one, one already gone counting as
removed; and so do its keyboard, its notification socket and its socket, but only where the look
proves that nothing listens there (`Paths.unheardAt`). Holding the ID's locks proves nothing of the
sockets: a daemon of another state directory that shares this runtime directory listens on the same
socket, and once a cleaner took the socket's lock file from its path, this process locks a new file
there while that daemon still holds the old one. What it cannot remove it says, in the system's
words (`Names.Outcome.failed`). -/
private def removeHeld (id : String) (gone : List Linger.Session.Migrate.File) :
    IO Linger.Session.Names.Outcome := do
  let state ← Paths.stateDir
  let waits := gone.filter (·.name.endsWith ".wait")
  if ← waits.anyM fun f => probedHeld (pathOf state f) then
    return .yielded
  let mut failed : Option String := none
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
      match ← (IO.FS.removeFile path).toBaseIO with
      | .ok () | .error (.noFileOrDirectory ..) =>
        pure ()
      | .error err =>
        if failed.isNone then
          failed := some (toString err)
  unless gone.isEmpty do
    if ← Paths.unheardAt id then
      for path in [← Paths.keysPath id, ← Paths.notifyPath id, ← Paths.socketPath id] do
        discard <| (IO.FS.removeFile path).toBaseIO
  match failed with
  | some why =>
    return .failed why
  | none =>
    return .made

/-- **Sweep the session ID `id`, which a rename or a load's move replaced under its name**, as its
caller does, holding the names lock and the ID's locks, once it placed the name or failed to: the
listings of the state directory, then the names directory, read in that order, and every file of
the ID goes as the names directory's sweep says of an ID a rename replaced
(`Linger.Session.names`), none unless both reads are whole, unless a command waits for one of its
reports (`removeHeld`). It throws nothing: what it cannot remove stays. -/
def sweepReplaced (id : String) : IO Unit := do
  try
    let listing ← stateListing
    let read ← readAll
    discard <| removeHeld id (Linger.Session.names.sweep read [] [id] (listingFor listing id) [])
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

/-- What a sweep tells of what it read and did (`sweep`), as the names directory's `told` says
(`Names.Told`, `records_named`), and the entries of the names directory it found but could not
read (`unread_refused`). -/
structure Told where
  /-- The IDs of the sessions whose records the sweep keeps though no name leads to them and which
  it cannot re-link (`Names.orphaned`). -/
  orphans : List String := []
  /-- The entries the sweep's re-links placed, each name and the ID it leads to. -/
  relinked : Table := []
  /-- The writes the sweep started that failed, each with why. -/
  failed : List (Linger.Session.Names.Write × String) := []
  /-- The writes the sweep did not start, as `Names.sweepMs` had passed. -/
  left : List Linger.Session.Names.Write := []
  /-- The entries of the names directory the sweep's read found but could not read, each name and
  why (`Names.unreadOf`). -/
  unread : List (String × Linger.Session.Names.Unread) := []

/-- What a sweep tells (`Told`), of what the names directory says it tells (`Names.told`) and of
the read of the names directory whose unreadable entries it tells (`Names.unread`). -/
private def toldBy (told : Linger.Session.Names.Told) (read : Linger.Session.Names.Read) : Told :=
  { orphans := told.orphans, relinked := told.relinked, failed := told.failed, left := told.left,
    unread := Linger.Session.names.unread read }

/-- **Place the entry that gives the key `name` to the session with ID `id`**, as a sweep's re-link
does holding the key's locks (`relinkOne`): a look holding them reads the state directory and the
names directory again (`readsNow`), and the entry is placed (`create`) only where the key is not
taken (`Names.taken`) of what that look found: of the table it read, as a load migrates it
(`Names.migrate`), over the IDs of the files its listings found but the lock file of the key this
process holds (`Names.sessionIds`, `besides`), and of what each session's name record says
(`Names.carriedIn`), so that no key a start is giving its session goes to another session. A key
taken, or an entry there, gives way to that start; a look that is not whole fails, saying why. -/
private def relinkFree (name id : String) : IO Linger.Session.Names.Outcome := do
  let reads ← readsNow
  match
    Linger.Session.Names.wholeOf Linger.Session.names.entryName Linger.Session.names.idOf
      reads.read,
    Linger.Session.Names.filesOf reads.listing with
  | .ok t, .ok files =>
    let files := besides name files
    let ids := Linger.Session.names.sessionIds files
    if
        Linger.Session.Names.taken ids (Linger.Session.Names.carriedIn files reads.contents)
          (Linger.Session.names.migrate ids t) name then
      return .yielded
    return if ← create name id then .made else .yielded
  | .error why, _ =>
    return .failed why
  | _, .error why =>
    return .failed why

/-- **Make a sweep's re-link that gives `name` to the session with ID `id`** (`Names.Write.relink`),
as a start's creation of an entry does (`create`), so that it replaces no entry a start placed
since the sweep read, which it gives way to: onto a key other than `id`, only holding that key's
locks, taken at one attempt, where a look holding them finds the key free (`relinkFree`), and
giving way to a start that holds them. It throws nothing, saying why it failed. -/
private def relinkOne (name id : String) : IO Linger.Session.Names.Outcome := do
  try
    if (Linger.Target.Name.check name).isSome && name != id then
      match ← Paths.withSessionLockIfFree name (relinkFree name id) with
      | some outcome =>
        return outcome
      | none =>
        return .yielded
    return if ← create name id then .made else .yielded
  catch err =>
    return .failed (toString err)

/-- Write the name record of the session with ID `id`, carrying `name`, as a sweep does
(`writeRecord`). It throws nothing, saying why it failed. -/
private def recordOne (id name : String) : IO Linger.Session.Names.Outcome := do
  try
    writeRecord id name
    return .made
  catch err =>
    return .failed (toString err)

/-- Remove the files `gone` of the session ID `id`, as a sweep does (`removeHeld`), holding the
ID's locks, taken at one attempt, so that it takes nothing of an ID a start claimed and holds,
which it gives way to. It throws nothing, saying why it failed. -/
private def removeOne (id : String) (gone : List Linger.Session.Migrate.File) :
    IO Linger.Session.Names.Outcome := do
  try
    match ← Paths.withSessionLockIfFree id (removeHeld id gone) with
    | some outcome =>
      return outcome
    | none =>
      return .yielded
  catch err =>
    return .failed (toString err)

/-- **Make the writes `planned`** that a sweep plans of what it read holding the names lock
(`held`), which it took at `since` on the monotonic clock, one after another, each as
`Names.nextWrite` starts it, so that none starts once `Names.sweepMs` has passed since it took the
lock: each re-link (`relinkOne`), each name record (`recordOne`) and each removal of the files the
sweep sweeps of an ID (`removeOne`); what came of each it started, in order. A name record that
would carry the name of a re-link that gave way to a start gives way with it, so that no record
carries a name a start took. -/
private def makeAll (held : Linger.Session.Names.Reads) (since : Nat)
    (planned : List Linger.Session.Names.Write) : IO (List Linger.Session.Names.Outcome) := do
  let mut left := planned
  let mut outcomes : Array Linger.Session.Names.Outcome := #[]
  let mut gaveWay : List String := []
  for _ in planned do
    match Linger.Session.names.nextWrite since (← Os.Shell.monotonicMs) left with
    | none =>
      break
    | some (write, rest) =>
      left := rest
      let outcome ←
        match write with
        | .relink name id =>
          relinkOne name id
        | .record id name =>
          if gaveWay.contains id then
            pure .yielded
          else
            recordOne id name
        | .remove id =>
          removeOne id
              ((Linger.Session.names.sweep held.read [] [] held.listing held.contents).filter
                (·.id == some id))
      if let .relink _ id := write then
        if outcome == .yielded then
          gaveWay := id :: gaveWay
      outcomes := outcomes.push outcome
  return outcomes.toList

/-- **Sweep the files no name leads to, and give each orphan whose records are there its name
back**, as a listing of every session does once it gave its rows: a first look without the names
lock reads the state directory (`readsNow`), and only where the names directory plans a write of
what it found (`Names.writes`) does the sweep take the lock, at one attempt, so that it never
waits for a rename; holding it, it reads again, in the same order, and, once `between` ran, makes
every write the names directory plans of those reads alone (`makeAll`), re-links, then name
records, then removals, each ID's holding the ID's locks, so that no rename moves an entry between
its reads and its writes, and none of an orphan whose records are there, nor any unless the reads
are whole (`records_named`). It throws nothing, and tells what the names directory says it tells
of what it read and did (`Names.told`): the orphans whose records it keeps and cannot re-link, the
entries its re-links placed, the writes that failed and those it did not start, of the reads it
took holding the lock, and where it took none, the orphans of its first look alone; and each entry
the read found but could not read (`unread_refused`). -/
def sweep (between : IO Unit := pure ()) : IO Told := do
  try
    let first ← readsNow
    if (Linger.Session.names.writes first (some first)).isEmpty then
      return toldBy (Linger.Session.names.told first none []) first.read
    let made ←
      withLockBy (← Os.Shell.monotonicMs) do
          let since ← Os.Shell.monotonicMs
          let held ← readsNow
          between
          return (held, ← makeAll held since (Linger.Session.names.writes first (some held)))
    match made with
    | some (held, outcomes) =>
      return toldBy (Linger.Session.names.told first (some held) outcomes) held.read
    | none =>
      return toldBy (Linger.Session.names.told first none []) first.read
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
(`sweepReplaced`), unless its session is there (`thereOf`). -/
private def pruneId (id : String) (own : Bool) : IO Unit := do
  let listing ← stateListing
  let read ← readAll
  let held := if ← waitedFor listing id then [id] else []
  let gone := (Linger.Session.names.prune read held listing).filter (·.2 == id)
  for e in gone do
    remove e.1
  if (own || !gone.isEmpty) && !thereOf held listing id then
    sweepReplaced id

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

/-! ## A rename that replaces a session -/

/-- **Replace the session with ID `gone`, which the name `new` led to, by a rename's placement of
`new`, `placeNew`**, as a rename that takes the name of an ended session does, holding the names
lock and the ID's locks: the steps the names directory says (`Names.replaces`, `replaced_gone`),
in order, each as `Names.Rename.Step` says: the replaced session's end record goes, one already
gone counting as gone, so that none of its records is there and no sweep re-links it; then the
entry of `new`, where `named` says it has one; then `placeNew` places the name; and then every file
of the replaced session goes (`sweepReplaced`), whether or not the name was placed, since the entry
removed may have been its last name. A step that fails throws, and no later step is made, which
leaves the session in a state the next sweep drops: `true` once the name was placed. -/
def replace (new gone : String) (named : Bool) (placeNew : IO Bool) : IO Bool := do
  let mut placed := false
  for step in Linger.Session.names.replaces do
    match step with
    | .forget =>
      match ← (IO.FS.removeFile (← Paths.recordPath gone)).toBaseIO with
      | .ok () | .error (.noFileOrDirectory ..) =>
        pure ()
      | .error err =>
        throw err
    | .unname =>
      if named then
        remove new
    | .place =>
      placed ← placeNew
    | .sweep =>
      sweepReplaced gone
  return placed

/-! ## The names a command reads -/

/-- The words a command throws with for a name `name` a read of the names directory tells nothing
of, where the command has no answer of its own for it. -/
private def unreadWords (name : String) : String :=
  s!"session '{name}': a read of the names directory tells nothing of it, so it stays as it is"

/-- The files the listings of the state directory find now but the lock file of the key `key`,
which this process holds (`besides`), and the IDs they have, as a command's load and a sweep
migrate the names table over (`Names.sessionIds`): whether some session's files have `key`,
`true` where the listings are not whole. -/
private def keyFiled (key : String) : IO Bool := do
  match ← filesNow with
  | some files =>
    return (Linger.Session.names.sessionIds (besides key files)).contains key
  | none =>
    return true

/-- Move the entry `old` of the table `table` to `new`, as a rename moves one, with a rename that
may not replace (`move`); onto a key that leads to the ID it is, holding that ID's locks, at one
attempt, while no session's files have it, as a look holding them finds (`keyFiled`), so that no
start takes the name meanwhile (`Paths.withSessionLockBy`), and then sweeping what files that ID
has, which no name leads to once the entry has the key (`sweepReplaced`): `false` when it moves
nothing. -/
private def migrateOne (table : Table) (old new : String) : IO Bool := do
  try
    if Linger.Session.names.resolve table new == some new then
      Paths.withSessionLockBy new (← Os.Shell.monotonicMs) do
          if ← keyFiled new then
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
moves to the name `Names.migrate` gives it, of the IDs of the files the listings of the state
directory find, as a sweep's migration reads them (`Names.sessionIds`), in the table's order
(`migrateOne`), and none where the listings are not whole. It stops at the first entry it cannot
move, which a later load moves. -/
private def migrateHeld (table : Table) : IO Unit := do
  let some files ← filesNow | return
  let after := Linger.Session.names.migrate (Linger.Session.names.sessionIds files) table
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

/-- Where `name` leads now, or why a read of the names directory tells nothing of it
(`Names.lookup`, `unread_refused`), as the directory holds it once a command's load moved what it
moves (`load`), a key no entry has read against its session's name record (`lookupRead`). -/
def lookup (name : String) : IO Linger.Session.Names.Lookup := do
  discard load
  lookupRead (← readAll) name

/-- The ID `name` leads to now, as a command reads it (`lookup`): `none` for none; a name a read of
the names directory tells nothing of throws, saying so. -/
def resolve (name : String) : IO (Option String) := do
  match ← lookup name with
  | .leads id =>
    return id
  | .unread _ =>
    throw (IO.userError (unreadWords name))

/-- The ID `name` leads to now (`Names.resolve`), in the table as the directory holds it (`read`):
a daemon's look at the name it was started under, which moves no entry and reads no name
record. -/
def leadsTo (name : String) : IO (Option String) := do
  return Linger.Session.names.resolve (← read) name

/-- The session `name` leads to now, `none` for none, or why a read of the names directory tells
nothing of it, which a command that names it refuses (`lookup`). -/
def find (name : String) : IO (Except Linger.Session.Names.Unread (Option Ref)) := do
  match ← lookup name with
  | .leads id =>
    return .ok (id.map ({ name, id := · }))
  | .unread why =>
    return .error why

/-- The name the session with ID `id` shows now, as a listing shows it (`shownOf`), in the table as
the directory holds it (`read`), its name record read only where no entry leads to it
(`recordOf`). -/
def nameOf (id : String) : IO (Option String) := do
  shownOf (← read) id (recordOf id)

/-- The name to say in a message about the session with ID `id`: the name it shows in the table as
the directory holds it (`Names.nameOf`), reading no name record, as a daemon reads none, or `?`
when linger cannot tell the name, because no name leads to the ID or the names table cannot be
read, since an ID is never shown as a name. Every use is a diagnostic, so it throws nothing: a
names table that cannot be read changes what a message says, and nothing that is done. -/
def said (id : String) : IO String := do
  try
    return (Linger.Session.names.nameOf (← read) id).getD "?"
  catch _ =>
    return "?"

/-- Let go of the claim of the fresh ID `id`, held as `fd`, that no entry was placed for: its name
record and its lock file go, holding it, since nothing names the ID. It throws nothing. -/
private def dropClaim (id : String) (fd : UInt32) : IO Unit := do
  try
    discard <| (IO.FS.removeFile (← Paths.namePath id)).toBaseIO
  catch _ =>
    pure ()
  try
    Os.Shell.unlinkHeld fd (← Paths.stateLockPath id)
  catch _ =>
    pure ()
  Os.Shell.close fd

/-- The ID a new session under `name` takes: the one `name` leads to (`lookup`), or, when it leads
nowhere, because no entry has it or because a renamed session holds the name's own ID, which its
name record says, a fresh one (`mint`), its name record written to carry the name (`writeRecord`)
before an entry is placed for it (`create`, `Names.claim_fresh`), since a rename may move the
entry as soon as it is placed, whose claim the reference holds until the command begins a request
of the ID (`Ref.letGo`); a name a read of the names directory tells nothing of throws, claiming
nothing. A start or a rename that places the name first wins, and then the name leads to that
one's session, and the fresh ID's claim and record go (`dropClaim`). -/
def claim (name : String) : IO Ref := do
  let table ← load
  -- a name a read tells nothing of gets no ID: a fresh one would start a session over it
  match ← lookupRead (← readAll) name with
  | .unread _ =>
    throw (IO.userError (unreadWords name))
  | .leads (some id) =>
    return { name, id }
  | .leads none =>
    pure ()
  let (id, held) ← mint
  let placed ←
    try
      writeRecord id name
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
