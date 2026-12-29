module

import Linger.Os.CoreCode.Env
import Linger.Session.CoreCode.Checkpoint
public import Linger.Session.WorldCode.Paths
import Os.WorldCode

public section

namespace Linger.Session.Shell.Record

def save (name : String) (flush : Bool) (record : Linger.Session.Record) : IO Unit := do
  let path ← Paths.recordPath name
  let bytes := ByteArray.mk (Linger.Session.store.writeRecord record).toArray
  if flush then
    Os.Shell.replaceFile Linger.Os.Env.fileMode path bytes
  else
    Os.Shell.placeFile Linger.Os.Env.fileMode path bytes

private def foundAt (path : String) : IO (Os.Found (List UInt8)) := do
  match ← Os.Shell.readFound path with
  | .found bytes =>
    return .found bytes.toList
  | .missing =>
    return .missing
  | .failed why =>
    return .failed why

private def loadAt (path : String) : IO (Option (List UInt8)) := do
  match ← foundAt path with
  | .found bytes =>
    return some bytes
  | .missing =>
    return none
  | .failed why =>
    throw (IO.userError s!"the end record {path} could not be read: {why}")

def load (name : String) : IO (Option (List UInt8)) := do
  loadAt (← Paths.recordPath name)

def loadListed (n : Paths.Listed) : IO (Option (List UInt8)) := do
  loadAt (← n.recordPath)

def foundListed (n : Paths.Listed) : IO (Os.Found (List UInt8)) := do
  foundAt (← n.recordPath)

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
