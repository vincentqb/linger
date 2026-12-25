module

import Linger.Os.CoreCode.Env
import Linger.Session.CoreCode.Checkpoint
public import Linger.Session.WorldCode.Paths
import Os.WorldCode

public section

/-! # Linger.Session.Shell.Record — a name's end record on disk

The record is `Paths.recordPath`, replaced whole and durably, as checkpoints are
(`Os.Shell.replaceFile`, the world claim `Disk.Durable`), but for the record a start places before
its program runs and the one a start that started nothing puts back, each whole and unflushed
(`Os.Shell.placeFile`), since a start waits for no flush. Only a process that holds the name
writes it: the daemon of its session, a start that failed, and a kill with no daemon to answer,
which leaves `dismissed` where it discards what the name keeps or hides a saved tmux pane. A reader
needs the name only to read a running record (`Record.settled`): one it reads while holding the
name is one whose daemon gave the name up without saying how its program ended. -/

namespace Linger.Session.Shell.Record

/-- Replace the name's end record with `record`, whole, unless `commit` says no right before the
replacement's commit, which then throws and leaves the record as it was: durably when `flush`
(`Os.Shell.replaceFile`), and otherwise flushing nothing (`Os.Shell.placeFile`), as a start writes
it before its program runs, which waits for no flush (`flushes_follow`). Every process on the host
then reads it; a crash may leave the record as it was, or one that tells no ending, until the
daemon's loop writes the record durably (`save`), which it asks for before its first round. -/
def writeIf (name : String) (flush : Bool) (commit : IO Bool) (record : Linger.Session.Record) :
    IO Unit := do
  let path ← Paths.recordPath name
  let bytes := ByteArray.mk (Linger.Session.store.writeRecord record).toArray
  if flush then
    Os.Shell.replaceFile Linger.Os.Env.fileMode path bytes commit
  else
    Os.Shell.placeFile Linger.Os.Env.fileMode path bytes commit

/-- Replace the name's end record with `record`, whole and durably (`Os.Shell.replaceFile`). -/
def save (name : String) (record : Linger.Session.Record) : IO Unit := do
  Os.Shell.replaceFile Linger.Os.Env.fileMode (← Paths.recordPath name)
      (ByteArray.mk (Linger.Session.store.writeRecord record).toArray)

/-- What a read of the end record at `path` finds (`Os.Shell.readFound`): its bytes, nothing only
where the system says that no file is there, ENOENT, or why the read failed otherwise, which tells
nothing of what is there. -/
private def foundAt (path : String) : IO (Os.Found (List UInt8)) := do
  match ← Os.Shell.readFound path with
  | .found bytes =>
    return .found bytes.toList
  | .missing =>
    return .missing
  | .failed why =>
    return .failed why

/-- The bytes of the end record at `path`, or `none` only where the system says that none is there
(`foundAt`); a read that failed otherwise throws, saying why. -/
private def loadAt (path : String) : IO (Option (List UInt8)) := do
  match ← foundAt path with
  | .found bytes =>
    return some bytes
  | .missing =>
    return none
  | .failed why =>
    throw (IO.userError s!"the end record {path} could not be read: {why}")

/-- The bytes of the name's end record, or `none` when there is none because no session has
taken the name. A record that exists but cannot be read throws. -/
def load (name : String) : IO (Option (List UInt8)) := do
  loadAt (← Paths.recordPath name)

/-- `load` for a session a listing named. -/
def loadListed (n : Paths.Listed) : IO (Option (List UInt8)) := do
  loadAt (← n.recordPath)

/-- What a read of the end record of a session a listing named finds (`foundAt`), as a listing
shows a saved session (`Session.Record.savedRow`): its bytes, no record, or why the read failed. -/
def foundListed (n : Paths.Listed) : IO (Os.Found (List UInt8)) := do
  foundAt (← n.recordPath)

/-- Put back bytes `load` gave, whole and flushing nothing (`Os.Shell.placeFile`), as the start
that changed them wrote, or remove the record when it gave none, one already gone counting as
removed: what a session whose program never started leaves, without a wait for the device, so that
no flush holds up the answer that nothing started. -/
def restore (name : String) (previous : Option (List UInt8)) : IO Unit := do
  let path ← Paths.recordPath name
  match previous with
  | some bytes =>
    Os.Shell.placeFile Linger.Os.Env.fileMode path (ByteArray.mk bytes.toArray)
  | none =>
    match ← (IO.FS.removeFile path).toBaseIO with
    | .ok () | .error (.noFileOrDirectory ..) =>
      pure ()
    | .error err =>
      throw err

end Linger.Session.Shell.Record
