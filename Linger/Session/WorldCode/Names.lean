module

import Linger.Os.CoreCode.Env
import Linger.Session.CoreCode.Names
import Linger.Session.WorldCode.Paths
import Linger.Target.CoreCode.Remote
import Os.WorldCode
public import Linger.Session.CoreSpec.Names

public section

namespace Linger.Session.Shell.Names

open Linger.Session.Names (Table)

structure Ref where
  name : String
  id : String
  claim : Option (IO.Ref (Option UInt32)) := none

def Ref.letGo (s : Ref) : IO Bool := do
  let some claim := s.claim | return false
  let some fd ← claim.get | return false
  claim.set none
  Os.Shell.close fd
  return true

def Ref.holdsClaim (s : Ref) : IO Bool := do
  let some claim := s.claim | return false
  return (← claim.get).isSome

def namesDir : IO String := do
  return (← Paths.stateDir) ++ "/names"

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

def read : IO Table := Paths.namesTable

def readAll : IO Linger.Session.Names.Read := Paths.namesRead

private def bytesOf : Os.Found ByteArray → Os.Found (List UInt8)
  | .found bytes => .found bytes.data.toList
  | .missing => .missing
  | .failed why => .failed why

private def place (op : Linger.Session.Names.Op) (src dst : String) : IO Bool := do
  match Linger.Session.names.call op with
  | .link =>
    Os.Shell.linkNew src dst
  | .renameNew =>
    Os.Shell.renameNew src dst
  | .replace =>
    throw (IO.userError "linger never places a name by replacing one")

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

private def flushesFile :
    Bool := match Linger.Session.names.flushes with
  | ⟨placed, _⟩ => placed

private def flushNames : IO Unit := do
  if Linger.Session.names.flushes.directory then
    discard <| Os.Shell.fsyncPath (← namesDir) (directory := true)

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

def move (old new : String) : IO Bool := do
  let src ← entryPath old
  let dst ← entryPath new
  if flushesFile then
    discard <| Os.Shell.fsyncPath src
  let moved ← place .move src dst
  if moved then
    flushNames
  return moved

def remove (name : String) : IO Unit := do
  IO.FS.removeFile (← entryPath name)
  flushNames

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
    try
      Os.Shell.unlinkHeld held path
    finally
      Os.Shell.close held

def withLock {α : Type} (action : IO α) : IO α := do
  match ← withLockBy ((← Os.Shell.monotonicMs) + Linger.Session.names.lockWaitMs) action with
  | some result =>
    return result
  | none =>
    throw (IO.userError "the names are being changed by another rename")

def recordOf (id : String) : IO (Os.Found (List UInt8)) := do
  return bytesOf (← Os.Shell.readFound (← Paths.namePath id))

def writeRecord (id name : String) : IO Unit := do
  match Linger.Session.names.recordCall with
  | .replace =>
    Os.Shell.replaceFresh Linger.Os.Env.fileMode (← Paths.namePath id)
        (ByteArray.mk (Linger.Session.names.recordBytes name).toArray)
  | _ =>
    throw (IO.userError "linger places a name record only by replacing it whole")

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

def shownOf (t : Table) (id : String) (record : IO (Os.Found (List UInt8))) : IO (Option String) :=
  do
  let found ←
    if t.any (·.2 == id) || (Linger.Session.names.nameOf t id).isNone then
      pure .missing
    else
      record
  return Linger.Session.names.shows t found id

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

private def filesIn (listing : Linger.Session.Names.Listing) : List Linger.Session.Names.File :=
  listing.flatMap fun (dir, found) =>
    match found with
    | .found names => names.map fun name => { dir, name }
    | _ => []

private def listingFor (listing : Linger.Session.Names.Listing) (id : String) :
    Linger.Session.Names.Listing :=
  listing.map fun (dir, found) =>
    (dir,
      match found with
      | .found names =>
        .found (names.filter fun name => ({ dir, name } : Linger.Session.Names.File).id == some id)
      | found => found)

private def besides (key : String) (files : List Linger.Session.Names.File) :
    List Linger.Session.Names.File :=
  files.filter (· != { dir := ".locks", name := key ++ ".lock" })

private def foundOf (t : Table) : Linger.Session.Names.Read :=
  .found
    (t.map fun e =>
      (Linger.Session.names.entryFile e.1, .found (Linger.Session.names.entryBytes e.2)))

private def pathOf (state : String) (f : Linger.Session.Names.File) : String :=
  if f.dir.isEmpty then s!"{state}/{f.name}" else s!"{state}/{f.dir}/{f.name}"

private def contentsOf (listing : Linger.Session.Names.Listing) :
    IO Linger.Session.Names.Contents := do
  let state ← Paths.stateDir
  let top := (filesIn listing).filter (·.dir.isEmpty)
  top.filterMapM fun f => do
      let some id := f.id | return none
      let ckpt : Linger.Session.Names.File := { dir := "", name := id ++ ".ckpt" }
      unless f.name == id ++ ".name" || (f.name == id ++ ".end" && !top.contains ckpt) do
        return none
      return some (f, bytesOf (← Os.Shell.readFound (pathOf state f)))

private def readsNow : IO Linger.Session.Names.Reads := do
  let listing ← stateListing
  let read ← readAll
  return { read, listing, contents := ← contentsOf listing }

private def probedHeld (path : String) : IO Bool := do
  try
    Os.Shell.lockHeld path
  catch _ =>
    return true

private def removeHeld (id : String) (gone : List Linger.Session.Names.File) :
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

def sweepReplaced (id : String) : IO Unit := do
  try
    let listing ← stateListing
    let read ← readAll
    discard <| removeHeld id (Linger.Session.names.sweep read [] [id] (listingFor listing id) [])
  catch _ =>
    pure ()

private def waitedFor (listing : Linger.Session.Names.Listing) (id : String) : IO Bool := do
  let state ← Paths.stateDir
  ((filesIn listing).filter fun f => f.id == some id && f.name.endsWith ".wait").anyM fun f =>
      probedHeld (pathOf state f)

structure Told where
  orphans : List String := []
  relinked : Table := []
  failed : List (Linger.Session.Names.Write × String) := []
  left : List Linger.Session.Names.Write := []
  unread : List (String × Linger.Session.Names.Unread) := []

private def toldBy (told : Linger.Session.Names.Told) (read : Linger.Session.Names.Read) : Told :=
  { orphans := told.orphans, relinked := told.relinked, failed := told.failed, left := told.left,
    unread := Linger.Session.names.unread read }

private def relinkFree (name id : String) : IO Linger.Session.Names.Outcome := do
  let reads ← readsNow
  match
    Linger.Session.Names.wholeOf Linger.Session.names.entryName Linger.Session.names.idOf
      reads.read,
    Linger.Session.Names.filesOf reads.listing with
  | .ok t, .ok files =>
    let files := besides name files
    if
        Linger.Session.Names.taken (Linger.Session.Names.idsIn files)
          (Linger.Session.Names.carriedIn files reads.contents) t name then
      return .yielded
    return if ← create name id then .made else .yielded
  | .error why, _ =>
    return .failed why
  | _, .error why =>
    return .failed why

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

private def recordOne (id name : String) : IO Linger.Session.Names.Outcome := do
  try
    writeRecord id name
    return .made
  catch err =>
    return .failed (toString err)

private def removeOne (id : String) (gone : List Linger.Session.Names.File) :
    IO Linger.Session.Names.Outcome := do
  try
    match ← Paths.withSessionLockIfFree id (removeHeld id gone) with
    | some outcome =>
      return outcome
    | none =>
      return .yielded
  catch err =>
    return .failed (toString err)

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

private def thereOf (held : List String) (listing : Linger.Session.Names.Listing) (id : String) :
    Bool := (Linger.Session.names.prune (foundOf [("x", id)]) held listing).isEmpty

private def pruneId (id : String) (own : Bool) : IO Unit := do
  let listing ← stateListing
  let read ← readAll
  let held := if ← waitedFor listing id then [id] else []
  let gone := (Linger.Session.names.prune read held listing).filter (·.2 == id)
  for e in gone do
    remove e.1
  if (own || !gone.isEmpty) && !thereOf held listing id then
    sweepReplaced id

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

def dropOwn (id : String) : IO Unit := do
  try
    discard <|
        withLockBy ((← Os.Shell.monotonicMs) + Linger.Session.names.lockWaitMs) do
          discard <| (Paths.withSessionLock id (pruneId id true)).toBaseIO
  catch _ =>
    pure ()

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

private def unreadWords (name : String) : String :=
  s!"session '{name}': a read of the names directory tells nothing of it, so it stays as it is"

def lookup (name : String) : IO Linger.Session.Names.Lookup := do
  lookupRead (← readAll) name

def resolve (name : String) : IO (Option String) := do
  match ← lookup name with
  | .leads id =>
    return id
  | .unread _ =>
    throw (IO.userError (unreadWords name))

def leadsTo (name : String) : IO (Option String) := do
  return Linger.Session.names.resolve (← read) name

def find (name : String) : IO (Except Linger.Session.Names.Unread (Option Ref)) := do
  match ← lookup name with
  | .leads id =>
    return .ok (id.map ({ name, id := · }))
  | .unread why =>
    return .error why

def nameOf (id : String) : IO (Option String) := do
  shownOf (← read) id (recordOf id)

def said (id : String) : IO String := do
  try
    return (Linger.Session.names.nameOf (← read) id).getD "?"
  catch _ =>
    return "?"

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

def claim (name : String) : IO Ref := do
  let table ← read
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
    if let some id :=
        Linger.Session.names.resolve (Linger.Session.names.claim table name id) name then
      return { name, id, claim := some (← IO.mkRef (some held)) }
  dropClaim id held
  match ← resolve name with
  | some other =>
    return { name, id := other }
  | none =>
    throw (IO.userError s!"session '{name}' could not be given an ID")

def reclaim (name id : String) : IO Bool := do
  let table ← read
  if Linger.Session.names.resolve table name == some id then
    return true
  if (Linger.Session.names.resolve table name).isNone && !table.any (·.2 == id) then
    discard <| create name id
  return (← leadsTo name) == some id

def recheck (s : Ref) : IO Unit := do
  try
    discard <| (withLock (reclaim s.name s.id)).toBaseIO
  finally
    discard <| s.letGo

end Linger.Session.Shell.Names
