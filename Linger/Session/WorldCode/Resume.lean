module

import Linger.Os.CoreCode.Env
import Os.WorldCode
import Linger.Session.CoreCode.Checkpoint
import Linger.Session.CoreCode.Offer
import Linger.Session.CoreCode.Process
public import Linger.Session.CoreSpec
public import Terminal.CoreCode.Vt
public import Linger.Session.WorldCode.Daemon.Loop
import Linger.Session.WorldCode.Paths

public section

namespace Linger.Session.Shell.Resume

open Linger.Session.Checkpoint (Ckpt)
open Linger.Session.Shell.Daemon (Save)

private def begun (k : Linger.Session.Offer.Keeper) (home id : String) : IO Bool := do
  let some dir := k.begun | return true
  let dir := System.FilePath.mk home / dir
  let .ok (.found projects) ← (Os.Shell.listFound dir.toString).toBaseIO | return false
  projects.anyM fun (project : String) => (dir / project / s!"{id}.jsonl").pathExists

private def talkOf (group : UInt32) (words : List String) :
    IO (Option (Linger.Session.Offer.Agent × String × List String)) := do
  let .ok (some home) ← Paths.home.toBaseIO | return none
  for k in [Linger.Session.Offer.claudeFiles, Linger.Session.Offer.kiroFiles] do
    let dir := System.FilePath.mk home / k.dir
    let .ok (.found names) ← (Os.Shell.listFound dir.toString).toBaseIO | continue
    let mut found : Option (String × String × List String) := none
    for name in names do
      let some stem := name.dropSuffix? k.suffix | continue
      let path := dir / name
      let .ok file ← path.metadata.toBaseIO | continue
      if file.type == .file && file.byteSize.toNat ≤ Linger.Session.Offer.recordCap then
        let .ok bytes ← (IO.FS.readBinFile path).toBaseIO | continue
        let some (pid, since, id) := k.reads stem.toString bytes | continue
        if 1 < pid && pid ≤ 0x7FFFFFFF then
          let pid := pid.toUInt32
          if (← Os.Shell.procStat pid).any (·.group == group.toNat) then
            let ws ← Os.Shell.cmdlineOf pid
            if
                Linger.Session.Offer.runs k.agent ws && found.all (since < ·.1) &&
                  (← begun k home id) then
              found := some (since, id, ws)
    if let some (_, id, ws) := found then
      return some (k.agent, id, ws)
  if
      Linger.Session.Offer.runs Linger.Session.Offer.codex words &&
        !words.any Linger.Session.Offer.codexAlone.contains then
    let mut found : Option (String × UInt32) := none
    for pid in ← Os.Shell.groupMembers group do
      let held := ((← Os.Shell.descriptors pid).getD []).map (·.2)
      if let some id := (held.filterMap Linger.Session.Offer.codexTalk).min? then
        if found.all (id < ·.1) then
          found := some (id, pid)
    if let some (id, pid) := found then
      return some (Linger.Session.Offer.codex, id, ← Os.Shell.cmdlineOf pid)
  return none

def look (fd pid : UInt32) (known : Linger.Session.Offer.Seen) :
    IO (Option Linger.Session.Offer.Seen × String) := do
  let dir ← Os.Shell.dirOf pid
  let some (leader, words, _) ← Os.Shell.foreground fd | return (none, dir)
  let own ←
    if leader == pid then
      pure words
    else
      Os.Shell.cmdlineOf pid
  let seen :=
    { known with
      own := Linger.Session.Offer.listed own,
      front := if leader == pid then none else some (Linger.Session.Offer.listed words),
      talk := none }
  if seen.command.isNone then
    return (some seen, dir)
  return (some { seen with talk := ← talkOf leader words }, dir)

def saver {Plan : Type} (M : Session.Machine Terminal.Vt.Vt Plan) (name : String) (first : Bool)
    (st : M.State) (asked : Save) : IO Unit := do
  let path ← Paths.ckptPath name
  let (line, dir) := asked.ran
  let snap := M.snapshot st
  let ck : Ckpt Terminal.Vt.Vt :=
    { snap with
      cwd := if dir.isEmpty then snap.cwd else dir,
      fields := snap.fields ++ Linger.Session.Offer.fields line, asked := some asked.wall }
  let bytes := Linger.Session.store.save ck
  unless first do
    Os.Shell.replaceFile Linger.Os.Env.fileMode path bytes
    return
  match Linger.Session.process.firstSave with
  | .link =>
    unless
      ← Os.Shell.createFile Linger.Os.Env.fileMode path bytes (sibling := some (path ++ ".tmp")) do
      throw (IO.userError s!"a checkpoint is already at {path}, which stays as it is")
  | .renameNew | .replace =>
    throw (IO.userError "linger places a new session's first checkpoint only by a link")

def dropCkpt (name : String) : IO Unit := do
  match ← (IO.FS.removeFile (← Paths.ckptPath name)).toBaseIO with
  | .ok () | .error (.noFileOrDirectory ..) =>
    pure ()
  | .error err =>
    throw err

def lookCkpt (name : String) : IO (Os.Found ByteArray) := do
  Os.Shell.readFound (← Paths.ckptPath name)

def readCkpt (name : String) : IO (Option ByteArray) := do
  match ← lookCkpt name with
  | .found bytes =>
    return some bytes
  | .missing =>
    return none
  | .failed why =>
    throw (IO.userError s!"checkpoint read failed: {why}")

def saveFinal {Plan : Type} (M : Session.Machine Terminal.Vt.Vt Plan) (name : String) (flush : Bool)
    (st : M.State) : IO Unit := do
  let path ← Paths.finalPath name
  let bytes := Linger.Session.store.save (M.snapshot st)
  if flush then
    Os.Shell.replaceFile Linger.Os.Env.fileMode path bytes
  else
    Os.Shell.placeFile Linger.Os.Env.fileMode path bytes

def lookFinal (name : String) : IO (Os.Found ByteArray) := do
  Os.Shell.readFound (← Paths.finalPath name)

def readFinal (name : String) : IO (Option ByteArray) := do
  match ← lookFinal name with
  | .found bytes =>
    return some bytes
  | .missing =>
    return none
  | .failed why =>
    throw (IO.userError s!"final screen read failed: {why}")

def dropFinal (name : String) : IO Bool := do
  match ← (IO.FS.removeFile (← Paths.finalPath name)).toBaseIO with
  | .ok () =>
    return true
  | .error (.noFileOrDirectory ..) =>
    return false
  | .error err =>
    throw err

def restoreFinal (name : String) : Option ByteArray → IO Unit
  | some bytes => do
    Os.Shell.placeFile Linger.Os.Env.fileMode (← Paths.finalPath name) bytes
  | none => discard <| dropFinal name

end Linger.Session.Shell.Resume
