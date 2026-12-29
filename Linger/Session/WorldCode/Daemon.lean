module

import Os.WorldCode
public import Linger.Session.CoreCode.Start
public import Terminal.CoreCode.Replay
import Linger.Session.CoreCode.Process
import Linger.Os.CoreCode.Env
import Linger.Os.CoreCode.Answer
import Linger.Session.WorldCode.Paths
import Linger.Session.WorldCode.Names
import Linger.Session.WorldCode.Inventory
import Linger.Session.WorldCode.Client
import Linger.Session.CoreCode.Names
import Linger.Session.CoreCode.Hold
import Linger.Session.CoreCode.Offer
import Linger.Session.WorldCode.Daemon.Hold
public import Linger.Session.WorldCode.Daemon.Loop
import Linger.Session.WorldCode.Daemon.Writers

public section

namespace Linger.Session.Shell.Daemon

open Os.Shell
open Linger.Session (Event Effect Outcome maxClients)
open Terminal
open Terminal.Replay (Plan)

def claimWaitLine (name : String) : String :=
  s!"linger: session '{name}' is busy; waiting up to {Linger.Session.process.claimWaitMs} ms for \
    its locks"

def firstWritesLine : String := "linger: waiting for the session's first writes to reach the disk"

def daemonLockLine (name : String) : String :=
  s!"linger: session '{name}' could not take its daemon lock; another runtime directory's \
    commands wait for its locks before they tell it is live"

def keyboardWhy (err : String) : String :=
  s!"its keyboard cannot be made, so nothing could be typed there: {err}"

def endingLine (name : String) : String :=
  s!"session '{name}' has ended; its daemon holds the name until its program and its last writes \
    are over"

def savedLine (name : String) (record : Option (List UInt8)) : String :=
  match record.bind Linger.Session.Record.decode with
  | some (.ended outcome) =>
    let how := (Linger.Session.Shell.Client.Ending.outcome outcome).describe
    if outcome.interrupts then
      s!"session '{name}' is saved ({how}); attach to resume it, or kill it to discard it"
    else
      s!"session '{name}' ended ({how}); attach to see it, which discards it, or kill it to \
        discard it"
  | _ => s!"session '{name}' is saved; attach to resume it, or kill it to discard it"

private def claimRetry (id name sockPath daemonPath : String) (deadline : Nat)
    (reported : IO.Ref Bool) (last : IO.Ref (Option Start.Heard)) (heard : Start.Heard → IO Unit) :
    IO Bool := do
  let holder : Linger.Session.Claim.Holder ←
    match ← Paths.holderAt sockPath daemonPath with
    | .daemon =>
      match Linger.Session.process.heard (← Inventory.lookFor id deadline) with
      | none =>
        pure .transient
      | some .nobody =>
        last.set none
        if ← Os.Shell.lockHeld daemonPath then
          pure .daemon
        else
          pure .transient
      | some .ended =>
        last.set (some .ended)
        pure .transient
      | some .live =>
        last.set (some .live)
        pure .daemon
    | .transient =>
      last.set none
      pure .transient
  match Linger.Session.names.onLock (some holder) ((← monotonicMs) ≥ deadline) with
  | .wait =>
    unless ← reported.get do
      reported.set true
      report (claimWaitLine name)
    nap deadline 10
  | _ =>
    if let some told← last.get then
      heard told
    return false

structure RecordFile (M : Session.Machine Terminal.Vt.Vt Plan) where
  load : IO (Option (List UInt8))
  save : Bool → Linger.Session.Record → IO Unit
  restore : Option (List UInt8) → IO Unit
  loadFinal : IO (Option ByteArray)
  saveFinal : Bool → M.State → IO Unit
  restoreFinal : Option ByteArray → IO Unit

private def holdSession (M : Session.Machine Terminal.Vt.Vt Plan) (id : String) (own : Bool)
    (st : M.State) (w : Linger.Session.Handoff.World) (signals keysFd notifyFd : Option UInt32) :
    IO Unit := do
  for lack in ← Os.Shell.lacks do
    report s!"linger: {lack.line}"
  let some base := M.pack st w | throw (IO.userError "an ended session has no worker")
  let exe := (← IO.appPath).toString
  let handed := ([w.listenFd, w.ptyFd] ++ w.locks).map UInt32.ofNat
  hold
      { id, own := if ← Os.Shell.procfs then "/proc/self/exe" else exe,
        kept := Session.holder.begin exe own base, ptyFd := UInt32.ofNat w.ptyFd,
        program := UInt32.ofNat w.childPid, signals, notifyFd, keysFd, handed := handed.toArray,
        childArgs := ← Paths.childArgs }
      exe

structure Request where
  take : IO Bool
  tell : Start.Report → IO Unit
  heard : Start.Heard → IO Unit := fun _ => pure ()

abbrev Recovered : Type :=
  Except (UInt8 × String) (Option (Terminal.Vt.Vt × String × List (String × String)))

private def failureOf : SpawnFailure → Linger.Session.Spawn.Failure
  | .directory why => .directory why
  | .notFound why => .notFound why
  | .notRunnable why => .notRunnable why
  | .tooBig why => .notRunnable why

private def resetOf (reset : Linger.Session.Spawn.Reset) : SpawnReset :=
  { dispositions := reset.dispositions, mask := reset.mask, descriptors := reset.descriptors,
    hugePages := reset.hugePages }

private def failureText (failure : Linger.Session.Spawn.Failure) (prog cwd : String) : String :=
  match failure with
  | .directory why => s!"cannot enter the directory {cwd}: {why}"
  | .notFound _ => s!"{prog}: not found"
  | .notRunnable why => s!"{prog}: cannot be run: {why}"

private def makeAt (path : String) (make : IO UInt32) : IO (Except String UInt32) := do
  discard <| (IO.FS.removeFile path).toBaseIO
  try
    return .ok (← make)
  catch err =>
    return .error (toString err)

private def bindAt (path lack : String) (make : IO UInt32) : IO (Option UInt32) := do
  match ← makeAt path make with
  | .ok fd =>
    return some fd
  | .error why =>
    report s!"linger: {lack}: {why}"
    return none

private def listenKeys (path : String) : IO UInt32 := do
  return (← listenThen path setNonblock).1

private def bindNotify (path : String) : IO (Option UInt32) :=
  bindAt path "the program's notifications go unread" (dgramBind path)

private def refreshFiles (id : String) : IO Unit := do
  let dirs ← Paths.dirs
  for path in Linger.Session.process.refreshed dirs.sockets dirs.state id do
    discard <| Os.Shell.setTimes path none

private def unbind (path : String) (fd : Option UInt32) : IO Unit := do
  if let some fd := fd then
    close fd
  discard <| (IO.FS.removeFile path).toBaseIO

def handedEnvironment : IO (List (List UInt8)) := do
  let mut held := ByteArray.empty
  let mut whole := none
  repeat
    match
      Linger.Session.process.handedStep held
        (← awaitHanded Linger.Session.process.handedWaitMs) with
    | .holds bytes =>
      held := bytes
    | .ends bytes =>
      whole := some bytes
      break
    | .refuses =>
      break
  close 3
  match whole.bind Linger.Session.process.takeEnvironment with
  | some entries =>
    return entries
  | none =>
    throw (IO.userError "descriptor 3 holds no environment a command handed this daemon")

private def standsOf (write : Task (Except IO.Error Unit)) : BaseIO Linger.Session.Disk.Stands := do
  unless ← IO.hasFinished write do
    return .running
  match ← IO.wait write with
  | .ok () =>
    return .landed
  | .error _ =>
    return .failed

def serve (M : Session.Machine Terminal.Vt.Vt Plan) (id name : String) (cwd : String)
    (argv : List String) (recover : Bool → IO Recovered) (record : RecordFile M) (client : String)
    (start : Option Request := none) (resume : Bool := false)
    (asks : Request := { take := pure true, tell := fun _ => pure () })
    (handed : Option (List (List UInt8)) := none) : IO Unit := do
  closeInherited
  let entries := handed.getD ((← environ).toList.map (·.data.toList))
  let pathVar (name : String) := (Linger.Session.process.varOf entries name).value name
  let deadline := (← monotonicMs) + Linger.Session.process.claimWaitMs
  let reported ← IO.mkRef false
  let last ← IO.mkRef (none : Option Start.Heard)
  let retry :=
    claimRetry id name (← Paths.socketPath id) (← Paths.daemonLockPath id) deadline reported last
      (start.getD asks).heard
  Paths.withSessionLockHeld id retry fun locks => do
      ignoreSighup
      let tell (r : Start.Report) : IO Unit := (start.getD asks).tell r
      let didNot (resumes : Bool) (why : String) : String :=
        s!"session '{name}' did not {if resumes then "resume" else "start"}: {why}"
      unless ← Names.reclaim name id do
        let why := s!"the name '{name}' now leads to another session"
        tell (.failed Linger.Os.Answer.notDone.code.toUInt8 (didNot resume why).toUTF8.toList)
        if start.isNone then
          throw (IO.userError why)
        return
      let sockPath ← Paths.socketPath id
      let some heard := Linger.Session.process.heard (← Inventory.lookFor id deadline) |
        do
          let why := s!"session is owned by another process ({sockPath})"
          tell (.failed Linger.Os.Answer.failed.code.toUInt8 (didNot resume why).toUTF8.toList)
          if start.isNone then
            throw (IO.userError why)
          return
      if let some req := start then
        let saved :=
          (Linger.Session.process.saved (← Os.Shell.lookFound (← Paths.ckptPath id))).getD true
        if resume then
          match Linger.Session.process.resumes heard saved with
          | .running =>
            req.tell .running
            return
          | .ending =>
            req.tell (.failed Linger.Os.Answer.notDone.code.toUInt8 (endingLine name).toUTF8.toList)
            return
          | .missing =>
            let why := s!"no session '{name}'"
            report s!"linger: {why}"
            req.tell (.missing why.toUTF8.toList)
            return
          | .resume =>
            pure ()
        else
          if let .held plan := Linger.Session.process.result heard saved none then
            match plan with
            | .saved =>
              match ← recover false with
              | .error (status, why) =>
                req.tell (.failed status why.toUTF8.toList)
              | .ok _ =>
                let line := savedLine name (← record.load.toBaseIO).toOption.join
                req.tell (.saved line.toUTF8.toList)
            | .ending =>
              req.tell
                  (.failed Linger.Os.Answer.notDone.code.toUInt8 (endingLine name).toUTF8.toList)
            | _ =>
              req.tell .running
            return
      if heard != .nobody then
        discard <| asks.take
        return
      let recovered ←
        if start.isSome && !resume then
          pure (.ok none)
        else
          recover !resume
      if let .error (status, why) := recovered then
        let missing := status == Linger.Os.Answer.notFound.code.toUInt8
        tell (if missing then .missing why.toUTF8.toList else .failed status why.toUTF8.toList)
        if start.isNone || missing then
          report s!"linger: {why}"
        return
      let saved := recovered.toOption.join
      let resumes := saved.isSome
      let refuse (why logged : String) : IO Unit := do
        tell (.failed Linger.Os.Answer.notDone.code.toUInt8 why.toUTF8.toList)
        if start.isNone then
          report s!"linger: {logged}"
      let mut cwd := cwd
      if let some (_, dir, _) := saved then
        let present ← System.FilePath.isDir dir
        let home : Except String (Option String) := if present then .ok none else pathVar "HOME"
        match home with
        | .error why =>
          refuse why (didNot resumes why)
          return
        | .ok home =>
          let home := Linger.Os.Env.homeDir home (some (← Paths.entryHome))
          match Linger.Os.Env.resumeIn name home dir present with
          | .ok run =>
            cwd := run
            if run != dir then
              report s!"linger: session '{name}' resumes in {run}: its directory {dir} is gone"
          | .error why =>
            refuse why why
            return
      let restore := saved.map (fun (vt, _, fields) => (vt, fields))
      let mut shell : Option String := none
      if argv.isEmpty then
        match pathVar "SHELL" with
        | .error why =>
          refuse why (didNot resumes why)
          return
        | .ok value =>
          shell := value
      discard <| (IO.FS.removeFile sockPath).toBaseIO
      let (prog, args) := Linger.Session.process.programOf (Linger.Os.Env.shellOf shell) argv
      let vt0 := M.bootVt (restore.map (·.1))
      let created ← realtimeS
      let fields :=
        match restore with
        | some (_, saved) => saved
        | none => Linger.Session.process.started client
      let offer := if argv.isEmpty then restore.bind (Linger.Session.Offer.saved ·.2) else none
      let metadata (pid : String) :=
        Linger.Session.process.metadata name pid (toString created)
            (String.intercalate " " (prog :: args.toList)) cwd (saved.map fun (_, dir, _) => dir) ++
          (offer.map ("offer", ·)).toList
      let previous ← record.load
      let previousFinal ←
        try
          record.loadFinal
        catch err =>
          report
              s!"linger: the final screen cannot be read, so a start that fails cannot put \
            it back: {err}"
          pure none
      let flush := Linger.Session.process.fenceFlushes .begin .record
      let removed ← Writers.call (.write .final) (record.restoreFinal none)
      let placed ←
        Writers.call (.write .record) do
            IO.ofExcept (← IO.wait removed)
            record.save flush (.running none)
      let stands : IO (Linger.Session.Disk.Kind → Linger.Session.Disk.Stands) := do
        let first ← standsOf removed
        let second ← standsOf placed
        return fun
          | .final => first
          | .record => second
          | .checkpoint | .log => .landed
      let decided : IO (Option Bool) := do
        return Linger.Session.process.fenceDecides .begin (← stands)
      unless ← within 1000 1 (return (← decided).isSome) do
        report firstWritesLine
        discard <| IO.wait placed
      let putBack : IO Unit := do
        let stood ← stands
        for k in Linger.Session.Disk.kinds do
          if stood k == .landed && Linger.Session.process.putsBack .begin false k then
            try
              match k with
              | .final =>
                record.restoreFinal previousFinal
              | .record =>
                record.restore previous
              | .checkpoint | .log =>
                pure ()
            catch err =>
              report s!"linger: putting back what the session's name kept failed: {err}"
      let started ← IO.mkRef false
      try
        unless (← decided) == some true do
          let why :=
            match ← IO.wait placed with
            | .error err => toString err
            | .ok () => "its first writes failed"
          tell
              (.failed Linger.Session.process.unsaved.code.toUInt8
                (didNot resumes why).toUTF8.toList)
          if start.isNone then
            report s!"linger: {didNot resumes why}"
          return
        unless Linger.Session.process.runs (← (start.getD asks).take) do
          return
        unless Linger.Session.process.begins restore.isSome do
          let why := "no save holds it"
          tell
              (.failed Linger.Session.process.unsaved.code.toUInt8
                (didNot resumes why).toUTF8.toList)
          if start.isNone then
            report s!"linger: {didNot resumes why}"
          return
        let (listenFd, daemonLock, keysPath, keys, notifyPath, notifyFd) ←
          listenThen sockPath fun _ => do
              let daemonLock ← Paths.takeDaemonLock id
              if daemonLock.isNone then
                report (daemonLockLine name)
              let keysPath ← Paths.keysPath id
              let notifyPath ← Paths.notifyPath id
              return (daemonLock, keysPath, ← makeAt keysPath (listenKeys keysPath), notifyPath,
                  ← bindNotify notifyPath)
        let keysFd := keys.toOption
        try
          if let .error err := keys then
            let why := keyboardWhy err
            tell
                (.failed Linger.Session.process.unsaved.code.toUInt8
                  (didNot resumes why).toUTF8.toList)
            if start.isNone then
              report s!"linger: {didNot resumes why}"
            return
          setNonblock listenFd
          let signals ←
            match ← signalPipe.toBaseIO with
            | .ok (sigRead, _) =>
              pure (some sigRead)
            | .error err =>
              report
                  s!"linger: waiting for the program's end on a timer, and a stop signal ends the \
                    daemon at once: {err}"
              pure none
          let spawned ←
            trySpawnPty (UInt32.ofNat (Terminal.Vt.clampDim vt0.colCount))
                (UInt32.ofNat (Terminal.Vt.clampDim vt0.rowCount)) cwd prog args
                (resetOf Linger.Session.process.reset)
                (some
                  ((Linger.Session.process.programEnv id notifyPath entries).toArray.map
                    List.toByteArray))
          if let .error reported := spawned then
            let failure := failureOf reported
            let why := didNot resumes (failureText failure prog cwd)
            tell (.failed (Linger.Session.process.failureStatus failure) why.toUTF8.toList)
            if start.isNone then
              throw (IO.userError why)
            return
          let .ok (pid, ptyFd) := spawned | return
          started.set true
          tell .started
          let w : Linger.Session.Handoff.World :=
            { listenFd := listenFd.toNat, ptyFd := ptyFd.toNat, childPid := pid.toNat,
              signals := (0, 0), locks := (locks ++ daemonLock.toList).map (·.toNat), conns := [],
              ptyIn := [], login := argv.isEmpty, asker := 0 }
          holdSession M id restore.isSome (M.boot vt0 fields (metadata (toString pid))) w signals
              keysFd notifyFd
        finally
          if let some fd := daemonLock then
            close fd
          unbind keysPath keysFd
          unbind notifyPath none
          unbind sockPath (some listenFd)
      finally
        unless ← started.get do
          putBack

def work (M : Session.Machine Terminal.Vt.Vt Plan) (id : String) (chan : UInt32) (held : Bool)
    (shell : String)
    (look :
      UInt32 → UInt32 → Linger.Session.Offer.Seen → IO (Option Linger.Session.Offer.Seen × String))
    (saver : Bool → M.State → Save → IO Unit) (dropCkpt : IO Unit) (record : RecordFile M) :
    IO Unit := do
  let own : IO (Option (UInt32 × UInt32)) := do
    match ← signalPipe.toBaseIO with
    | .ok fds =>
      return some fds
    | .error err =>
      report s!"linger: a stop signal ends the session's worker at once: {err}"
      return none
  let mut signals ←
    if held then
      pure none
    else
      own
  Writers.beginLoop
  let exe := (← IO.appPath).toString
  for chunk in Session.talk.say (.here exe) do
    writeAll chan chunk
  let mut part := ByteArray.empty
  let mut words : List Linger.Session.Hold.Told := []
  while words.isEmpty do
    let some bytes ← read chan 65536 | throw (IO.userError "the session's holder ended")
    let some (told, rest) :=
      Session.talk.told
        (part ++ bytes) | throw (IO.userError "the session's holder said what is no word")
    part := rest
    words := told
  let .start start :: _ :=
    words | throw (IO.userError "the session's holder did not say where to start")
  let some r :=
    Session.worker.resume M
      start | throw (IO.userError "this image does not read the session its holder keeps")
  let w := r.world
  let listenFd := UInt32.ofNat w.listenFd
  let ptyFd := UInt32.ofNat w.ptyFd
  let conns := if held then w.conns else []
  let mut stops : List UInt8 := []
  if held then
    if w.signals != (0, 0) then
      let sigRead := UInt32.ofNat w.signals.1
      if let .ok bytes← (signalRead sigRead).toBaseIO then
        stops := bytes.toList
      close sigRead
      close (UInt32.ofNat w.signals.2)
    signals ← own
  let shown (fd : Nat) : Bool := (M.peers r.st).any fun p => p.id == fd && p.attached
  let conns : List Conn :=
    conns.map fun c =>
      { fd := UInt32.ofNat c.fd, closeBy := c.closeBy,
        box := Session.outbox.owing (ByteArray.mk c.owed.toArray) (shown c.fd) }
  let failed :=
    (M.peers r.st).filterMap fun p => if conns.any (·.fd.toNat == p.id) then none else some p.id
  Writers.hang
  let isOwn ← IO.mkRef start.own
  let save (st : M.State) (asked : Save) : IO Unit := do
    saver (!(← isOwn.get)) st asked
    isOwn.set true
  let drop : IO Unit := do
    if ← isOwn.get then
      dropCkpt
      isOwn.set false
  let noted :=
    if w.conns.any (!·.owed.isEmpty) then notedCap start.base.size
    else (start.notes.map (·.size)).sum
  let shows := M.record r.st
  let offered := (M.metadata r.st).lookup "offer"
  let offer : Option Linger.Session.Offer.Due :=
    if shows.lookup "behind" == shows.lookup "outseq" then offered.map ({ line := · }) else none
  let mut rt : Rt M :=
    { st := r.st, listenFd, ptyFd, chan, part, offer, seen := { login := w.login, shell, offered },
      wroteAt := ← monotonicMs, look := some (look ptyFd (UInt32.ofNat w.childPid)),
      noted := (noted, start.base.size),
      world :=
        { w with
          signals := (0, 0), conns := [], asker := 0 },
      ended := start.ended, conns, owned := ← IO.mkRef (conns.map (·.fd)), failed,
      signals := signals.map (·.1), signalWrite := signals.map (·.2), stops, saveCkpt := save,
      dropCkpt := drop, saveRecord := record.save true, saveFinal := record.saveFinal,
      dropFinal := record.restoreFinal none, refreshFiles := refreshFiles id, exe,
      childArgs := ← Paths.childArgs }
  rt := words.foldl Rt.hears rt
  let cols := UInt32.ofNat (Terminal.Vt.clampDim (M.screen r.st).colCount)
  let rows := UInt32.ofNat (Terminal.Vt.clampDim (M.screen r.st).rowCount)
  try
    if (← winsizeGet ptyFd) != (cols, rows) then
      winsizeSet ptyFd cols rows
  catch err =>
    report s!"linger: setting the terminal's size failed: {err}"
  rt ← settle rt
  for effect in r.ending do
    match effect with
    | .record _ | .checkpoint | .dropCheckpoint | .finalScreen | .dropFinalScreen | .exit =>
      rt := (← runEffect rt effect).1
    | _ =>
      pure ()
  if held && w.asker != 0 then
    let (asked, events) ← runEffect rt (.send w.asker .done)
    rt ← pump asked events
  run id rt
  for fd in listenFd :: ptyFd :: w.locks.map UInt32.ofNat do
    close fd
  discard <| rt.say .over

end Linger.Session.Shell.Daemon
