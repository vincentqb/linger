module

import Linger.Os.CoreCode.Env
import Linger.Session.CoreCode.Checkpoint
public import Linger.Session.WorldCode.Paths
import Os.WorldCode

public section

/-! # Linger.Session.Shell.Record — a name's end record on disk

The record is `Paths.recordPath`, replaced whole and durably, as checkpoints are
(`Os.Shell.replaceFile`, the world claim `Disk.Durable`). Only a process that holds the name
writes it: the daemon of its session, a start that failed, and a kill with no daemon to answer,
which leaves `dismissed` where it discards what the name keeps or hides a saved tmux pane. A reader
needs the name only to read a running record (`Record.settled`): one it reads while holding the
name is one whose daemon gave the name up without saying how its program ended. -/

namespace Linger.Session.Shell.Record

/-- Replace the name's end record with `record`, whole and durably, unless `commit` says no right
before the replacement's commit (`Os.Shell.replaceFile`), which then throws and leaves the record
as it was. -/
def saveIf (name : String) (commit : IO Bool) (record : Linger.Session.Record) : IO Unit := do
  Os.Shell.replaceFile Linger.Os.Env.fileMode (← Paths.recordPath name)
      (ByteArray.mk (Linger.Session.store.writeRecord record).toArray) commit

/-- Replace the name's end record with `record`, whole and durably (`saveIf`). -/
def save (name : String) (record : Linger.Session.Record) : IO Unit :=
  saveIf name (pure true) record

/-- The bytes of the end record at `path`, or `none` when there is none. -/
private def loadAt (path : String) : IO (Option (List UInt8)) := do
  if !(← System.FilePath.pathExists path) then
    return none
  return some (← IO.FS.readBinFile path).toList

/-- The bytes of the name's end record, or `none` when there is none because no session has
taken the name. A record that exists but cannot be read throws. -/
def load (name : String) : IO (Option (List UInt8)) := do
  loadAt (← Paths.recordPath name)

/-- `load` for a session a listing named. -/
def loadListed (n : Paths.Listed) : IO (Option (List UInt8)) := do
  loadAt (← n.recordPath)

/-- Put back bytes `load` gave, whole, or remove the record when it gave none: what a session
whose program never started leaves. -/
def restore (name : String) (previous : Option (List UInt8)) : IO Unit := do
  let path ← Paths.recordPath name
  match previous with
  | some bytes =>
    Os.Shell.replaceFile Linger.Os.Env.fileMode path (ByteArray.mk bytes.toArray)
  | none =>
    if ← System.FilePath.pathExists path then
      IO.FS.removeFile path

end Linger.Session.Shell.Record
