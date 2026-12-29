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

/-! # Linger.Session.Shell.Resume — checkpoint hooks

The daemon decides *when*; this module looks at what runs in its session (`look`), serializes with
the proven codec and replaces the file whole and durably (`Os.Shell.replaceFile`, the world claim
`Disk.Durable`), but for a new session's first save, which creates it and never replaces one
(`saver`), reads the file's bytes for `Linger.App.Recovery.decide` to judge, and surfaces save, read
and delete errors for the daemon to log without exiting.
-/

namespace Linger.Session.Shell.Resume

open Linger.Session.Checkpoint (Ckpt)
open Linger.Session.Shell.Daemon (Save)

/-- Whether the agent whose files `k` says has kept the conversation `id` on disk: one it names in a
process's file before the first message is none to go on with. -/
private def begun (k : Linger.Session.Offer.Keeper) (home id : String) : IO Bool := do
  let some dir := k.begun | return true
  let dir := System.FilePath.mk home / dir
  let .ok (.found projects) ← (Os.Shell.listFound dir.toString).toBaseIO | return false
  projects.anyM fun (project : String) => (dir / project / s!"{id}.jsonl").pathExists

/-- The agent that runs in the process group `group`, whose leader has the words `words`, the ID of
the conversation it is in with a person, and the words it runs with, as the agent itself tells: by
the file Claude Code and Kiro keep of each of their processes (`Offer.Keeper`), or the one of its
conversation that Codex holds open (`Offer.codexTalk`), the first of those there are, since an
agent's own agents come later. None when no agent tells one, or linger cannot read it. -/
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

/-- What runs in the session whose program is the process `pid`, on the terminal `fd`, as the system
tells it now, of what its daemon knew of it: the words of that program and those of the one in the
terminal's foreground (`Os.Shell.foreground`), and, where a command runs (`Offer.Seen.command`), the
conversation it is in when it is an agent (`talkOf`); none when the system tells no foreground, as on
a host without `/proc` or once the leader of its process group ended. With it, the directory the
session's program is in, as the daemon reads it itself, running nothing (`Os.Shell.dirOf`), or `""`
when it cannot be read. -/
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

/-- The checkpoint hook of one daemon, which runs the session machine `M`: write the session's
snapshot, its terminal state and record fields, with what the daemon gives it, when it asked for the
save, the second since the epoch (`Checkpoint.Ckpt.asked`), and what runs in the session, to its
checkpoint, whole and durably. With `first`, the save is a new session's first, placed as the
session's process says (`Process.firstSave`): by a link, which the file system refuses where a file
is there (`Os.Shell.createFile`), so that a checkpoint a start's look missed, or one that came
since, stays as it is, and the save then throws, saying so (`start_keeps_saved`); its bytes go first
to the sibling every save of the checkpoint writes, `<id>.ckpt.tmp`, which only the daemon that holds
the session's locks writes. Otherwise it replaces the file (`Os.Shell.replaceFile`): a crash leaves
the previous checkpoint or this one, and this one once the hook returns. A resume reopens where the
session's program was, and in the snapshot's directory, the start's, where the daemon knows no other,
as on a host without `/proc` (`Os.Lack.directory`); and it offers the line of the command that ran
(`Offer.Holds`). -/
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

/-- Delete the session's checkpoint; no file, which `ENOENT` alone says, is not an error, and any
other failure throws. -/
def dropCkpt (name : String) : IO Unit := do
  match ← (IO.FS.removeFile (← Paths.ckptPath name)).toBaseIO with
  | .ok () | .error (.noFileOrDirectory ..) =>
    pure ()
  | .error err =>
    throw err

/-- What a read of the session's checkpoint found (`Os.Shell.readFound`): its bytes; no file, which
`ENOENT` alone says; or why the read failed, which never reads as no file. Whether the bytes decode
is `Linger.App.Recovery.decide`'s to say: bytes that do not are never taken for no file. -/
def lookCkpt (name : String) : IO (Os.Found ByteArray) := do
  Os.Shell.readFound (← Paths.ckptPath name)

/-- The bytes of the session's checkpoint, `none` when there is no file, which `ENOENT` alone says;
any other failure of its read throws (`lookCkpt`). -/
def readCkpt (name : String) : IO (Option ByteArray) := do
  match ← lookCkpt name with
  | .found bytes =>
    return some bytes
  | .missing =>
    return none
  | .failed why =>
    throw (IO.userError s!"checkpoint read failed: {why}")

/-! ## The name's final screen

`Paths.finalPath`, in the checkpoint's format and replaced whole as a checkpoint is: the terminal
a session's program left when it ended by itself (`Effect.finalScreen`), which a capture shows
once the session has ended and nothing ever resumes. Only the daemon that holds the name writes
it: durably, after it told everyone how the program ended and before it gives the name up
(`flushes_follow`), and until then it answers a capture itself; the next session that takes the
name, by a start or a rename, removes it, and a kill discards it. -/

/-- Leave the snapshot of the session machine `M`'s state as the name's final screen, whole: its
terminal and record fields, with the directory the daemon recorded it started in, since its
program has ended, so no live directory remains to read. Durably when `flush`
(`Os.Shell.replaceFile`), as the release waits for it (`flushes_follow`), and otherwise flushing
nothing (`Os.Shell.placeFile`): every process on the host then reads it, and a crash may leave none,
or one the device never got. -/
def saveFinal {Plan : Type} (M : Session.Machine Terminal.Vt.Vt Plan) (name : String) (flush : Bool)
    (st : M.State) : IO Unit := do
  let path ← Paths.finalPath name
  let bytes := Linger.Session.store.save (M.snapshot st)
  if flush then
    Os.Shell.replaceFile Linger.Os.Env.fileMode path bytes
  else
    Os.Shell.placeFile Linger.Os.Env.fileMode path bytes

/-- What a read of the name's final screen found (`Os.Shell.readFound`): its bytes; no file, which
`ENOENT` alone says; or why the read failed, which never reads as no file. -/
def lookFinal (name : String) : IO (Os.Found ByteArray) := do
  Os.Shell.readFound (← Paths.finalPath name)

/-- The bytes of the name's final screen, `none` when there is none, which `ENOENT` alone says;
any other failure of its read throws (`lookFinal`). -/
def readFinal (name : String) : IO (Option ByteArray) := do
  match ← lookFinal name with
  | .found bytes =>
    return some bytes
  | .missing =>
    return none
  | .failed why =>
    throw (IO.userError s!"final screen read failed: {why}")

/-- Remove the name's final screen: whether there was one. -/
def dropFinal (name : String) : IO Bool := do
  match ← (IO.FS.removeFile (← Paths.finalPath name)).toBaseIO with
  | .ok () =>
    return true
  | .error (.noFileOrDirectory ..) =>
    return false
  | .error err =>
    throw err

/-- Put back the bytes `readFinal` gave, whole and flushing nothing (`Os.Shell.placeFile`), as the
start that removed them flushed nothing, or remove the final screen when it gave none. -/
def restoreFinal (name : String) : Option ByteArray → IO Unit
  | some bytes => do
    Os.Shell.placeFile Linger.Os.Env.fileMode (← Paths.finalPath name) bytes
  | none => discard <| dropFinal name

end Linger.Session.Shell.Resume
