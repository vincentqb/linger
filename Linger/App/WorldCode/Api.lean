module

import Os.CoreCode.Tail
public import Os.CoreSpec
public import Linger.Session.WorldCode.Paths
import Linger.Session.WorldCode.Names
import Linger.Session.WorldCode.Daemon
import Linger.Session.WorldCode.Daemon.Writers
public import Linger.Session.WorldCode.Client
import Linger.Session.WorldCode.Inventory
import Linger.Target.CoreCode.Remote
import Terminal.CoreCode.Render
import Linger.Display.CoreCode.Alert
import Linger.Display.CoreCode.Listing
import Linger.Os.CoreCode.Env
public import Linger.Os.CoreSpec
public import Linger.Session.CoreSpec
public import Linger.App.CoreSpec
import Linger.App.CoreCode.Cli
import Linger.App.CoreCode.Client
import Linger.App.CoreCode.Recovery
import Linger.App.CoreCode.Serve
public import Linger.App.WorldCode.Remote
import Linger.Session.WorldCode.Resume
import Linger.Session.WorldCode.Record
public import Linger.Session.CoreCode.Machine -- shake: keep
import Linger.Display.CoreCode.Status
import Linger.Session.CoreCode.Names
import Linger.Session.CoreCode.Process
public import Linger.Target.CoreSpec
import Linger.App.CoreCode.RemoteClient

public section

namespace Linger.App.Api

open Linger.Session.Shell
open Linger.Session.Shell.Inventory
open Os.Shell
open Linger.Session.Wire (Msg)
open Linger.Os (Answer)

structure Source where
  rows : Linger.Session.Records → IO (List (List (String × String)))
  row : String → IO (Option (List (String × String)))
  adopt : String → List String → Nat → IO Bool
  dismiss : String → Nat → IO Bool
  save : IO String

def Source.none : Source :=
  { rows := fun _ => pure [], row := fun _ => pure Option.none, adopt := fun _ _ _ => pure false,
    dismiss := fun _ _ => pure false, save := pure "" }

structure Remote where
  config : IO (List (String × Linger.Target.Remote.Transport))
  terminal : Bool := false

structure Watched where
  name : String
  connect : UInt32 → IO (Option (UInt32 × List (String × String)))
  again : IO (Except Os.Connect.Failure UInt32)
  final : IO (Option Terminal.Vt.Vt) := pure none
  mode : Linger.Session.Mode := .readOnly
  refused : String → IO Unit := fun _ => pure ()

abbrev Went : Type := Except UInt8 Linger.Session.Attach.End

abbrev Types : Type := UInt32 → List UInt8 → IO (Nat × Linger.App.Send.Heard)

structure Tty where
  attach :
    (name : String) →
      Client.Reaches →
        Linger.Session.Mode → Option Types → Option Watched → IO Linger.Session.Attach.End
  view : (name : String) → Terminal.Vt.Vt → (hold : Bool) → IO Unit
  looks : Option (Serve.Table.Look → IO Unit) := none
  asks : Option Linger.App.Remote.Asks := none

structure Env where
  dirs : Paths.Dirs
  client : String
  exe : String
  source : Source := Source.none
  remote : Option Remote := none
  say : Said → IO Unit := fun _ => pure ()
  tell : Said → IO Unit := fun _ => pure ()
  input : Option ByteArray := none
  serve : Option (IO Found) := none
  table : Option (String → Bool → IO Found) := none
  tty : Option Tty := none
  left : Option UInt32 := none

inductive Shown where
  | nothing
  | bytes (bytes : ByteArray)
  | rows (porcelain : Bool) (rows : List (List (String × String)))
  | text (text : String)

structure Reply where
  found : Found
  shown : Shown := .nothing
  after : IO Unit := pure ()

private def say (env : Env) (text : String) : IO Unit := env.say { text }

private def sayFresh (env : Env) (text : String) : IO Unit := env.say { text, fresh := true }

private def beginDaemon (env : Env) (log : String) (args : List String) : IO UInt32 := do
  spawnDetached Linger.Os.Env.fileMode env.exe ("__handed" :: (← Paths.childArgs) ++ args).toArray
      log (some (Linger.Session.process.handEnvironment ((← environ).toList.map (·.data.toList))))

private abbrev socketWaitCapMs : Nat := Linger.App.client.socketWaitCapMs

private def recordFile (name : String) : Daemon.RecordFile Session.impl :=
  { load := Record.load name, save := Record.save name, restore := Record.restore name,
    loadFinal := Resume.readFinal name, saveFinal := Resume.saveFinal Session.impl name,
    restoreFinal := Resume.restoreFinal name }

private def noSession (env : Env) (name : String) : IO Found := do
  say env s!"no session '{name}'"
  return .missing

def tellMs : Nat := 1000

private def Env.waits (env : Env) (id name : String) (asked : Bool := false)
    (stopAt : Option Nat := none) : IO Client.Waiting := do
  let now ← monotonicMs
  return { due := ← IO.mkRef (some (now + tellMs)), quiet := tellMs,
           tell := env.tell { text := Linger.App.client.waitingSays name asked }, stopAt,
           left := env.left, id := some id, knocks := ← IO.mkRef (Client.unknocked now) }

private def listens (s : Names.Ref) : IO Bool := do
  match ← Client.reach s.id with
  | .ok fd =>
    close fd
    return true
  | .error failure =>
    return failure == .busy

private def paneLine (name : String) : String :=
  s!"no session '{name}': the latest tmux-resurrect save has a pane of that name, which `linger \
    resume {name}` runs"

private def endedIn (info : List (String × String)) : Bool :=
  Linger.Session.process.heard (.answered info) == some .ended

private def recoveryFound (answer : Answer) : Found :=
  if answer == .notFound then .missing else if answer == .failed then .unknown else .refused

private def unresolvedFound (env : Env) (name : String) (why : Linger.Session.Names.Unread) :
    IO Found := do
  let (answer, text) := Linger.App.client.unresolved name (← Paths.stateDir) why
  say env text
  return recoveryFound answer

private def findNamed (env : Env) (name : String) : IO (Except Found (Option Names.Ref)) := do
  match ← Names.find name with
  | .ok found =>
    return .ok found
  | .error why =>
    return .error (← unresolvedFound env name why)

private def refusalText (s : Names.Ref) (read : Os.Found ByteArray) : IO String := do
  return Linger.App.client.unloaded .checkpoint s.name (← Paths.ckptPath s.id) read

private def refused (env : Env) (s : Names.Ref) (answer : Answer) (read : Os.Found ByteArray) :
    IO Found := do
  say env (← refusalText s read)
  return recoveryFound answer

private def recoverFor (s : Names.Ref) (create : Bool) : IO Daemon.Recovered := do
  let read ← Resume.lookCkpt s.id
  match Linger.App.client.recover create read with
  | .fresh =>
    return .ok none
  | .resume ck =>
    return .ok (some (ck.vt, ck.cwd, ck.fields))
  | .refuse answer =>
    return .error ((Linger.App.cli.code answer).toUInt8, ← refusalText s read)

private def writeReport (path : String) (report : Linger.Session.Start.Report) : IO Unit := do
  Os.Shell.writeFile Linger.Os.Env.fileMode s!"{path}.tmp" (ByteArray.mk report.encode.toArray)
  IO.FS.rename s!"{path}.tmp" path

private def ticketPath (report : String) : String := s!"{report}.ticket"

private def takeTicket (report : String) : IO Bool := do
  try
    IO.FS.removeFile (ticketPath report)
    return true
  catch _ =>
    return false

private def waitPath (report : String) : String := s!"{report}.wait"

private def holdWait (report : String) : IO UInt32 := do
  let fd ← Os.Shell.flock Linger.Os.Env.fileMode (waitPath report)
  if fd < 0 then
    throw (IO.userError s!"another process holds the wait lock {waitPath report}")
  return fd.toUInt64.toUInt32

private def endWait (report : String) (fd : UInt32) : IO Unit := do
  try
    Os.Shell.unlinkHeld fd (waitPath report)
  catch _ =>
    pure ()
  close fd
  try
    if
        Linger.Session.Start.Report.decode (← IO.FS.readBinFile report).toList matches
          some .started then
      IO.FS.removeFile report
  catch _ =>
    pure ()

private def settle (report : String) : IO Unit := do
  try
    unless ← Os.Shell.lockHeld (waitPath report) do
      try
        IO.FS.removeFile report
      catch _ =>
        pure ()
      if ← System.FilePath.pathExists (waitPath report) then
        let fd ← Os.Shell.flock Linger.Os.Env.fileMode (waitPath report)
        if fd ≥ 0 then
          let held := fd.toUInt64.toUInt32
          try
            Os.Shell.unlinkHeld held (waitPath report)
          finally
            close held
  catch _ =>
    pure ()

private abbrev startWaitMs : Nat := Linger.App.client.startWaitMs

private abbrev takenWaitMs : Nat := Linger.App.client.takenWaitMs

private def reportTaken (report : String) (capMs : Nat) : IO Bool := do
  let deadline := (← monotonicMs) + capMs + takenWaitMs
  let waits : IO Bool := do
    try
      Os.Shell.lockHeld (waitPath report)
    catch _ =>
      pure false
  while ← waits do
    unless ← nap deadline 10 do
      break
  match ← (IO.FS.removeFile report).toBaseIO with
  | .ok () =>
    return false
  | .error (.noFileOrDirectory ..) =>
    return true
  | .error _ =>
    return false

private def keepEnding (id : String) (r : Linger.Session.Start.Report) (committed logged : Bool) :
    IO Unit := do
  let line : Option (List UInt8) :=
    match r with
    | .saved why | .failed _ why | .missing why => some why
    | .started | .running => none
  if let some why := line then
    unless logged || r matches .missing _ do
      Daemon.report s!"linger: {String.fromUTF8Lossy why.toByteArray}"
  if let .failed status _ := r then
    discard <|
        (Paths.withSessionLock id do
            let there :=
              (← Paths.thereAt (← Paths.ckptPath id)) || (← Paths.thereAt (← Paths.recordPath id))
            if committed || !there then
              Record.save id (flush := true) (.ended (.exited status))).toBaseIO

private structure Asked where
  req : Daemon.Request
  finish : Bool → IO Unit

private def daemonRequest (report id : String) (capMs : Nat) : IO Asked := do
  let took ← IO.mkRef (none : Option Bool)
  let committed ← IO.mkRef false
  let wrote ← IO.mkRef (none : Option Linger.Session.Start.Report)
  let takeOnce : IO Bool := do
    if let some held← took.get then
      return held
    let held ← takeTicket report
    took.set (some held)
    return held
  let take : IO Bool := do
    if (← took.get).isNone && (← takeOnce) then
      let waits ←
        try
          Os.Shell.lockHeld (waitPath report)
        catch _ =>
          pure true
      if waits then
        committed.set true
      else
        took.set (some false)
    takeOnce
  let tell (r : Linger.Session.Start.Report) : IO Unit := do
    if ← takeOnce then
      writeReport report r
      if r matches .started then
        settle report
      else
        wrote.set (some r)
  let finish (logged : Bool) : IO Unit := do
    let taken ←
      match ← took.get, ← wrote.get with
      | some false, _ =>
        pure (some true)
      | some true, some _ =>
        some <$> reportTaken report capMs
      | _, _ =>
        pure none
    if let some taken := taken then
      if Linger.Session.process.keeps taken then
        if let some r← wrote.get then
          keepEnding id r (← committed.get) logged
      else
        Names.dropOwn id
    settle report
  return { req := { take, tell }, finish }

def serveDaemon (report id name cwd client : String) (cmd : List String)
    (handed : Option (List (List UInt8))) : IO Answer := do
  let asked ← daemonRequest report id socketWaitCapMs
  let req := asked.req
  let told ← IO.mkRef false
  let held ← IO.mkRef (none : Option Linger.Session.Start.Report)
  let heard ← IO.mkRef (none : Option Linger.Session.Start.Heard)
  let resumes ← IO.mkRef false
  let tells (r : Linger.Session.Start.Report) : IO Unit := do
    told.set true
    unless r matches .started do
      held.set (some r)
  let recover (create : Bool) : IO Daemon.Recovered := do
    resumes.set true
    let recovered ← recoverFor { name, id } create
    resumes.set (recovered matches .ok (some _))
    return recovered
  try
    Daemon.serve Session.impl id name cwd cmd recover (recordFile id) client (asks :=
        { req with
          tell := tells, heard := (heard.set <| some ·) })
        (handed := handed)
    return .done
  catch err =>
    unless ← told.get do
      match ← heard.get with
      | some .live | some .ended =>
        discard <| req.take
      | _ =>
        let verb := if ← resumes.get then "resume" else "start"
        tells
            (.failed (Linger.App.cli.code .failed).toUInt8
              s!"session '{name}' did not {verb}: {err}".toUTF8.toList)
    Daemon.report s!"linger: {err}"
    return .notDone
  finally
    if let some r← held.get then
      req.tell r
    asked.finish true

private def serveRequest (report id name verb : String) (serve : Daemon.Request → IO Unit) :
    IO Answer := do
  let asked ← daemonRequest report id startWaitMs
  let req := asked.req
  let logged ← IO.mkRef false
  let told ← IO.mkRef false
  let held ← IO.mkRef (none : Option Linger.Session.Start.Report)
  let heard ← IO.mkRef (none : Option Linger.Session.Start.Heard)
  let tell (r : Linger.Session.Start.Report) : IO Unit := do
    told.set true
    if r matches .started then
      req.tell r
    else
      held.set (some r)
  try
    serve
        { req with
          tell, heard := (heard.set <| some ·) }
    return .done
  catch err =>
    unless ← told.get do
      match ← heard.get with
      | some .live =>
        tell .running
      | some .ended =>
        tell (.failed (Linger.App.cli.code .notDone).toUInt8 (Daemon.endingLine name).toUTF8.toList)
      | _ =>
        tell
            (.failed (Linger.App.cli.code .failed).toUInt8
              s!"session '{name}' did not {verb}: {err}".toUTF8.toList)
    Daemon.report s!"linger: {err}"
    logged.set true
    return .notDone
  finally
    if let some r← held.get then
      req.tell r
    asked.finish (← logged.get)

def serveStart (report id name cwd client : String) (argv : List String)
    (handed : Option (List (List UInt8))) : IO Answer := do
  serveRequest report id name "start" fun req => do
      Daemon.serve Session.impl id name cwd argv (recoverFor { name, id }) (recordFile id) client
          (some req) (handed := handed)

private def takeReport (path : String) : IO (Option (Option Linger.Session.Start.Report)) := do
  match ← (System.FilePath.metadata path).toBaseIO with
  | .ok _ =>
    pure ()
  | .error (.noFileOrDirectory ..) =>
    return none
  | .error err =>
    throw err
  match ← (IO.FS.readBinFile path).toBaseIO with
  | .error (.noFileOrDirectory ..) =>
    return none
  | .error err =>
    throw err
  | .ok bytes =>
    match ← (IO.FS.removeFile path).toBaseIO with
    | .ok () =>
      return some (Linger.Session.Start.Report.decode bytes.toList)
    | .error (.noFileOrDirectory ..) =>
      return none
    | .error err =>
      throw err

private inductive Waited where
  | told (report : Option Linger.Session.Start.Report)
  | took (timedOut : Bool)
  | silent
  | untold
  | answered

private def awaitReport (pid : UInt32) (report : String) (capMs : Nat := startWaitMs)
    (answers : IO Bool := pure false) : IO Waited := do
  let deadline := (← monotonicMs) + capMs
  let mut bounded := true
  repeat
    let ended := !(← alive pid)
    if ← answers then
      unless ← alive pid do
        discard <| takeTicket report
        try
          IO.FS.removeFile report
        catch _ =>
          pure ()
      return .answered
    if let some told← takeReport report then
      unless ← alive pid do
        if ← answers then
          return .answered
      return .told told
    if ended then
      return if ← takeTicket report then .took false else .silent
    if bounded then
      unless ← nap deadline 10 do
        if ← takeTicket report then
          return .took true
        bounded := false
    else
      unless ← nap (deadline + takenWaitMs) 10 do
        return .untold
  return .silent

private def beginRequest (env : Env) (s : Names.Ref) (report log : String) (args : List String) :
    IO (UInt32 × UInt32) := do
  let wait ← holdWait report
  try
    Names.recheck s
    Os.Shell.writeFile Linger.Os.Env.fileMode (ticketPath report) ByteArray.empty (fresh := true)
  catch err =>
    endWait report wait
    throw err
  try
    return (← beginDaemon env log args, wait)
  catch err =>
    discard <| takeTicket report
    endWait report wait
    Names.dropOwn s.id
    throw err

private def spawnDaemon (env : Env) (s : Names.Ref) (report cwd : String) (cmd : List String) :
    IO (UInt32 × UInt32) := do
  beginRequest env s report (← Paths.logPath s.id)
      (["__daemon", report, s.id, s.name, cwd, env.client] ++ cmd)

private def endBegan (began : IO.Ref (Option (UInt32 × String × Option UInt32))) : IO Unit := do
  if let some (pid, report, some wait)← began.get then
    began.set (some (pid, report, none))
    endWait report wait

private def startRefused (env : Env) (s : Names.Ref) : IO Found := do
  say env s!"session '{s.name}' is running"
  return .refused

private def toldLine (env : Env) (line : List UInt8) (fallback : String) (found : Found) :
    IO Found := do
  say env (Client.replyText fallback line)
  return found

private def failedFound (status : UInt8) : Found :=
  match Linger.App.cli.ofCode status.toUInt32 with
  | .notDone => .refused
  | _ => .unstarted status

private abbrev logLineCap : Nat := 4096

private def lastLogLine (log : String) : IO (Option String) := do
  try
    unless (← System.FilePath.metadata log).type == .file do
      return none
    let tail := ({} : Os.Tail).add logLineCap (← IO.FS.readBinFile log)
    let lines := (String.fromUTF8Lossy (tail.lines logLineCap)).splitOn "\n"
    return (lines.filter (!·.isEmpty)).getLast?
  catch _ =>
    return none

private def endingOf (log : String) (waited : Waited) : IO String := do
  unless waited matches .took _ | .silent do
    return ""
  match ← lastLogLine log with
  | some line =>
    return s!"its log ends: {line}"
  | none =>
    return "its log says nothing"

private def awaitDaemonEnd (pid : UInt32) (waited : Waited) : IO Unit := do
  let ends :=
    match waited with
    | .told (some .started) => false
    | .told _ => true
    | _ => false
  if ends then
    let deadline := (← monotonicMs) + takenWaitMs
    while ← alive pid do
      unless ← nap deadline 10 do
        return

private def putBackUnsaved (id : String) : IO Unit := do
  try
    Paths.withSessionLock id do
        if
            (← (System.FilePath.metadata (← Paths.ckptPath id)).toBaseIO) matches
              .error (.noFileOrDirectory ..) then
          if (← Record.load id).bind Linger.Session.Record.decode matches some (.running _) then
            Record.restore id none
  catch _ =>
    pure ()

private def startStatus (env : Env) (s : Names.Ref) (log : String) (waited : Waited)
    (ending : String) (capMs : Nat := startWaitMs) : IO Found := do
  let said := if waited matches .untold then none else some (waited matches .told (some .started))
  match Linger.Session.process.answer (waited matches .took _) said, waited with
  | .started, _ =>
    return .done
  | .notStarted, .told (some .running) =>
    startRefused env s
  | .notStarted, .told (some (.saved line)) =>
    toldLine env line s!"session '{s.name}' is saved" .refused
  | .notStarted, .told (some (.failed status line)) =>
    toldLine env line s!"session '{s.name}' did not start: no reason" (failedFound status)
  | .notStarted, .told none =>
    do
      say env s!"session '{s.name}' did not start: the daemon's report is unreadable"
      return .unknown
  | .notStarted, .took true =>
    do
      say env
          s!"session '{s.name}' did not start: its daemon did not answer within \
        {capMs / 1000} s, so it starts nothing ({ending})"
      return .late
  | .notStarted, .took false =>
    do
      say env s!"session '{s.name}' did not start: its daemon ended first ({ending})"
      return .unknown
  | .notStarted, _ =>
    do
      say env s!"session '{s.name}': its daemon ended without saying whether it started ({ending})"
      return .unknown
  | .unknown, _ =>
    do
      say env
          s!"session '{s.name}': its daemon has not said within {(capMs + takenWaitMs) / 1000} s \
          whether it started (see {log})"
      return .untold

private def heardOf (id : String) (waiting : Client.Waiting) :
    IO (Option Linger.Session.Start.Heard) := do
  match ← meet id waiting with
  | .answered fd fields =>
    close fd
    return Linger.Session.process.heard (.answered fields)
  | .refused _ =>
    return Linger.Session.process.heard .refused
  | .gone =>
    return some .nobody
  | .left =>
    return none

private def cmdStart (env : Env) (s : Names.Ref) (argv : List String) : IO Found := do
  if let some heard← heardOf s.id (← env.waits s.id s.name) then
    if let .held plan := Linger.Session.process.result heard false none then
      unless plan == .ending do
        return ← startRefused env s
  let report ← Paths.startReportPath s.id s!"{← getpid}-{← IO.rand 0 0xFFFFFFFF}"
  let cwd := (← IO.Process.getCurrentDir).toString
  let log ← Paths.logPath s.id
  let (pid, wait) ←
    beginRequest env s report log (["__start", report, s.id, s.name, cwd, env.client] ++ argv)
  let (waited, ending) ←
    try
      let waited ← awaitReport pid report
      pure (waited, ← endingOf log waited)
    finally
      endWait report wait
  awaitDaemonEnd pid waited
  if waited matches .took false | .silent then
    putBackUnsaved s.id
    Names.dropOwn s.id
  startStatus env s log waited ending

def serveResume (report id name cwd client : String) (handed : Option (List (List UInt8))) :
    IO Answer := do
  serveRequest report id name "resume" fun req => do
      Daemon.serve Session.impl id name cwd [] (recoverFor { name, id }) (recordFile id) client
          (some req) (resume := true) (handed := handed)

def serveWorker (id : String) (chan : UInt32) (held : Bool) : IO Unit := do
  let shell := (← (Paths.pathVar "SHELL").toBaseIO).toOption.join
  Daemon.work Session.impl id chan held (Linger.Os.Env.shellOf shell) Resume.look
      (Resume.saver Session.impl id) (Resume.dropCkpt id) (recordFile id)

private def sayMoved (env : Env) (s : Names.Ref) (info : List (String × String)) : IO Unit := do
  if let some saved := info.lookup "saved_dir" then
    let ran := (info.lookup "start_dir").getD "$HOME"
    say env s!"session '{s.name}' resumed in {ran}: its directory {saved} is gone"

private def resumeStatus (env : Env) (s : Names.Ref) (log : String) (waited : Waited)
    (ending : String) : IO Found := do
  let runs := waited matches .told (some .started) || waited matches .told (some .running)
  let said := if waited matches .untold then none else some runs
  match Linger.Session.process.answer (waited matches .took _) said, waited with
  | .started, .told (some .started) =>
    do
      if let .answered fd info← meet s.id (← env.waits s.id s.name) then
        close fd
        sayMoved env s info
      return .done
  | .started, _ =>
    return .done
  | .notStarted, .told (some (.missing line)) =>
    toldLine env line s!"no session '{s.name}'" .missing
  | .notStarted, .told (some (.failed status line)) =>
    toldLine env line s!"session '{s.name}' did not resume: no reason" (failedFound status)
  | .notStarted, .told _ =>
    do
      say env s!"session '{s.name}' did not resume: the daemon's report is unreadable"
      return .unknown
  | .notStarted, .took true =>
    do
      say env
          s!"session '{s.name}' did not resume: its daemon did not answer within \
        {startWaitMs / 1000} s, so it starts nothing ({ending})"
      return .late
  | .notStarted, .took false =>
    do
      say env s!"session '{s.name}' did not resume: its daemon ended first ({ending})"
      return .unknown
  | .notStarted, _ =>
    do
      say env s!"session '{s.name}': its daemon ended without saying whether it resumed ({ending})"
      return .unknown
  | .unknown, _ =>
    do
      say env
          s!"session '{s.name}': its daemon has not said within \
          {(startWaitMs + takenWaitMs) / 1000} s whether it resumed (see {log})"
      return .untold

private def adoptPane (env : Env) (name : String) (cmd : List String) : IO Unit := do
  if ← env.source.adopt name cmd ((← monotonicMs) + Linger.App.client.heldNameMs) then
    say env s!"session '{name}' exists; using it, not the saved tmux pane"

private def resumesHome (s : Names.Ref) : IO (Option String) := do
  let metadata ← (System.FilePath.metadata (← Paths.ckptPath s.id)).toBaseIO
  unless metadata.toOption.any (·.type == .file) do
    return none
  match Linger.App.client.recover false (← Resume.lookCkpt s.id) with
  | .resume saved =>
    if ← System.FilePath.isDir saved.cwd then
      return none
    return some saved.cwd
  | _ =>
    return none

private def refuseBeforeStart (s : Names.Ref) (cmd : List String) : IO Unit := do
  if let some dir← resumesHome s then
    discard <| IO.ofExcept (Linger.Os.Env.resumeIn s.name (← Paths.home) dir false)
  if cmd.isEmpty then
    discard <| Paths.pathVar "SHELL"

private def noneHolds (s : Names.Ref) : IO Bool := do
  try
    Paths.withSessionLock s.id do
        let look ← lookFor s.id ((← monotonicMs) + Linger.Session.process.replyMs)
        let saved ← Paths.thereAt (← Paths.ckptPath s.id)
        return (Linger.Session.process.heard look).map (Linger.Session.process.resumes · saved) ==
            some .missing
  catch _ =>
    return false

private def cmdResume (env : Env) (s : Names.Ref) : IO Found := do
  adoptPane env s.name []
  match ← heardOf s.id (← env.waits s.id s.name) with
  | some .live =>
    return .done
  | _ =>
    if ← Paths.thereAt (← Paths.ckptPath s.id) then
      refuseBeforeStart s []
    else
      if ← noneHolds s then
        return ← noSession env s.name
    let report ← Paths.startReportPath s.id s!"{← getpid}-{← IO.rand 0 0xFFFFFFFF}"
    let cwd := (← IO.Process.getCurrentDir).toString
    let log ← Paths.logPath s.id
    let (pid, wait) ←
      beginRequest env s report log ["__resume", report, s.id, s.name, cwd, env.client]
    let (waited, ending) ←
      try
        let waited ← awaitReport pid report
        pure (waited, ← endingOf log waited)
      finally
        endWait report wait
    awaitDaemonEnd pid waited
    if waited matches .took false | .silent then
      putBackUnsaved s.id
      Names.dropOwn s.id
    resumeStatus env s log waited ending

private def undecoded (name : String) : IO (Option (Answer × Os.Found ByteArray)) := do
  let read ← Resume.lookCkpt name
  match Linger.App.client.recover true read with
  | .refuse answer =>
    return some (answer, read)
  | _ =>
    return none

private def connectUpsert (env : Env) (s : Names.Ref) (cmd : List String)
    (began : IO.Ref (Option (UInt32 × String × Option UInt32))) (lookAgain : IO (Option Went)) :
    IO (Except (Except Found Went) Unit) := do
  if ← listens s then
    return .ok ()
  let cwd := (← IO.Process.getCurrentDir).toString
  if Linger.App.client.starts (← began.get).isSome then
    refuseBeforeStart s cmd
    let report ← Paths.startReportPath s.id s!"{← getpid}-{← IO.rand 0 0xFFFFFFFF}"
    let (pid, wait) ← spawnDaemon env s report cwd cmd
    began.set (some (pid, report, some wait))
  let log ← Paths.logPath s.id
  let some (pid, report, _) ←
    began.get | throw (IO.userError s!"daemon for '{s.name}' did not come up (see {log})")
  match ← awaitReport pid report socketWaitCapMs (listens s) with
  | .answered =>
    return .ok ()
  | waited =>
    let ending ← endingOf log waited
    endBegan began
    awaitDaemonEnd pid waited
    if let .told (some (.missing line)) := waited then
      return .error (.error (← toldLine env line s!"no session '{s.name}'" .missing))
    if waited matches .took false | .silent then
      putBackUnsaved s.id
    if waited matches .silent then
      if let some outcome← lookAgain then
        return .error (.ok outcome)
    if waited matches .took false | .silent then
      if let some (answer, ckpt)← undecoded s.id then
        return .error (.error (← refused env s answer ckpt))
      Names.dropOwn s.id
    return .error (.error (← startStatus env s log waited ending socketWaitCapMs))

private def invalidTarget (env : Env) : IO Found := do
  say env s!"invalid session name or malformed name@host target (use {Paths.nameRule})"
  return .invalid

abbrev remoteQueryLimit : Nat := 4

abbrev remoteQueryTimeoutMs : Nat := 3000

private def resolveRemotes (env : Env) (remote : Bool) :
    IO (Option (List (String × Linger.Target.Remote.Transport))) := do
  if !remote then
    return some []
  match env.remote with
  | none =>
    say env "no transport reaches a remote host: this caller runs none"
    return none
  | some remote =>
    return some (← remote.config)

private inductive Listed where
  | records (records : List Serve.Record)
  | refused
  | silent (errors : List String)

private def listedOf (output : Command.Fed (List ExactJSON.Value)) : Listed :=
  let silent := Listed.silent (Remote.errorLines output.stderr)
  match Linger.App.Serve.remote.heard output.stdout output.exitCode with
  | .answered .done shows => (shows.records?.map .records).getD silent
  | .refused => .refused
  | _ => silent

private def listRemotes (client : String)
    (hosts : Array (String × Linger.Target.Remote.Transport)) : IO (Except UInt8 (Array Listed)) :=
  do
  let signals ← IO.mkRef (#[] : Array (Std.Async.Signal.Waiter × Std.Async.AsyncTask Int))
  let jobs ← IO.mkRef (#[] : Array (Nat × IO.Ref (Option (Command.Feeding (List ExactJSON.Value)))))
  let listed ←
    try
      for signal in [Std.Async.Signal.sigterm, .sigint, .sighup] do
        let waiter ← Std.Async.Signal.Waiter.mk signal true
        try
          let task ← waiter.wait
          signals.modify (·.push (waiter, task))
        catch e =>
          waiter.stop
          throw e
      let deadline := (← monotonicMs) + remoteQueryTimeoutMs
      let mut outputs : Array Listed := Array.replicate hosts.size (.silent [])
      let mut next := 0
      while next < hosts.size || !(← jobs.get).isEmpty do
        if let some signal← ({ waiters := ← signals.get } : Os.Shell.Watched).came then
          return .error signal
        if (← monotonicMs) ≥ deadline then
          break
        while
          next < hosts.size && (← jobs.get).size < remoteQueryLimit && (← monotonicMs) < deadline do
          let index := next
          next := next + 1
          let pending ← IO.mkRef none
          jobs.modify (·.push (index, pending))
          try
            if let cmd :: args := Linger.Target.Remote.argv hosts[index]!.2 then
              pending.set
                  (some
                    (←
                      Command.startFeeding cmd args.toArray
                          (Linger.App.Serve.remote.lines client "sessions/list"
                              (Serve.Listed.json { names? := none })).toUTF8
                          Remote.kept))
          catch err =>
            outputs := outputs.set! index (.silent (Remote.errorLines (toString err)))
        let mut running := #[]
        for (index, pending) in ← jobs.get do
          try
            if let some output← Command.Feeding.poll pending then
              outputs := outputs.set! index (listedOf output)
          catch _ =>
            pure ()
          if (← pending.get).isSome then
            running := running.push (index, pending)
        jobs.set running
        if !running.isEmpty then
          unless ← nap deadline 5 do
            break
      for (index, pending) in ← jobs.get do
        try
          if let some output← Command.Feeding.finish pending then
            outputs := outputs.set! index (listedOf output)
        catch _ =>
          pure ()
      pure outputs
    finally
      for (_, pending) in ← jobs.get do
        try
          Command.Feeding.stop pending
        catch _ =>
          pure ()
      for (waiter, _) in ← signals.get do
        waiter.stop
  if let some signal← ({ waiters := ← signals.get } : Os.Shell.Watched).came then
    return .error signal
  return .ok listed

private def summaryText : IO String := do
  let (rows, _) ←
    localRows (some ((← monotonicMs) + Linger.App.client.summaryMs)) (statusOnly := true)
  return Linger.Display.status.summary
      (rows.map fun info => (Linger.Display.Listing.statusOf info).attention)

private def titleSampleMs : Nat := 1000

private def unsentSaid (env : Env) (name : String) (unsent : Nat) : IO Unit := do
  try
    sayFresh env (Linger.App.client.unsentSays name unsent)
  catch _ =>
    pure ()

private def attentionSample (own : String) (since : Nat)
    (previous : Option (List (String × Linger.Display.Status.Attention)))
    (known : List (String × Nat)) : IO Client.Sample := do
  let stopAt := (← monotonicMs) + titleSampleMs
  let (rows, _) ← localRows (some stopAt) (statusOnly := true)
  let statuses := Linger.Display.listing.held Linger.Display.Listing.statusOf previous rows
  let starts := Linger.Display.Alert.starts rows
  let announced := Linger.Display.listing.announce since known starts own
  let (told, _) ←
    if announced.isEmpty then
      pure ([], [])
    else
      localRows (some stopAt) (only := some announced) (view := true)
  let alerts :=
    announced.map fun name =>
      Linger.Display.listing.notification name
        (((told.find? (·.lookup "name" == some name)).bind (·.lookup "notice")).getD "")
  return { summary := Linger.Display.status.summary (statuses.map (·.2)), statuses,
           known := Linger.Display.Alert.known known starts, alerts }

private def endingTold : Client.Ending → Linger.Session.Ending
  | .outcome outcome => .program outcome
  | .saved signal => .saved signal

private def unshown (_ : ByteArray) : IO Unit := pure ()

private def handOver (env : Env) (fd : UInt32) : IO (Option String) := do
  let waiting ← Client.Waiting.quietly (some ((← monotonicMs) + Linger.App.client.upgradeWaitMs))
  match ← Client.oneShotOn fd (.upgrade env.exe.toUTF8.toList) unshown waiting with
  | .done | .exited _ =>
    return none
  | .refused why =>
    return some why
  | .lost why =>
    return some why
  | .silent =>
    return some "it did not answer"

private inductive Reached where
  | spoken (fd : UInt32) (fields : List (String × String))
  | refused (fields : List (String × String))
  | unheard (why : String)
  | gone
  | left

def noKeyboard (name : String) : String :=
  s!"session '{name}' has no keyboard: nothing can be typed there; attach --read-only shows it"

private def spokenOn (fd : UInt32) (fields : List (String × String)) : IO Reached := do
  if Linger.Session.wire.admits ((fields.lookup "wire").bind String.toNat?) then
    return .spoken fd fields
  close fd
  return if endedIn fields then .gone else .refused fields

private def whenMet (s : Names.Ref) (waiting : Client.Waiting)
    (k : UInt32 → List (String × String) → IO Reached) : IO Reached := do
  match ← meet s.id waiting with
  | .answered fd fields =>
    k fd fields
  | .refused why =>
    return .unheard why
  | .gone =>
    return .gone
  | .left =>
    return .left

private def reachOn (env : Env) (s : Names.Ref) (act : Act) (waiting : Client.Waiting) :
    IO Reached :=
  whenMet s waiting fun fd fields => do
    match Linger.App.client.handover act Linger.App.cli.build fields with
    | .handOver =>
      let kept ←
        try
          handOver env fd
        finally
          close fd
      whenMet s waiting fun fd fields => do
          if let some why := kept then
            unless endedIn fields do
              say env s!"kept the older daemon: {why}"
          spokenOn fd fields
    | .keep =>
      spokenOn fd fields

private def watchConnect (env : Env) (s : Names.Ref) (left : UInt32) :
    IO (Option (UInt32 × List (String × String))) := do
  let env := { env with left := some left }
  match ← reachOn env s (.attach .readOnly []) (← env.waits s.id s.name) with
  | .spoken fd fields =>
    return some (fd, fields)
  | .refused fields =>
    say env (Linger.App.client.refusal s.name fields)
  | .unheard why =>
    say env s!"session '{s.name}' did not say which wire level it speaks ({why})"
  | .gone =>
    say env s!"session '{s.name}' has no running daemon to watch"
  | .left =>
    pure ()
  return none

private def finalScreen (s : Names.Ref) : IO (Option Terminal.Vt.Vt) := do
  let deadline := (← monotonicMs) + Linger.App.client.heldNameMs
  repeat
    let holder ← Paths.holderAt (← Paths.socketPath s.id) (← Paths.daemonLockPath s.id)
    let found ← Resume.lookFinal s.id
    if found matches .missing then
      if holder == .daemon then
        if ← nap deadline 10 then
          continue
      break
    match Linger.App.client.recover false found with
    | .resume ck =>
      return some ck.vt
    | _ =>
      break
  return none

def watch (env : Env) (target : String) (follow : Watched → IO Found) : IO Found :=
  Paths.withDirs env.dirs do
    match Linger.Target.Remote.parseTarget target with
    | none =>
      invalidTarget env
    | some parsed =>
      match parsed.host with
      | some host =>
        say env s!"no transport carries a watch of '{Linger.Target.Remote.scrub host}'"
        return .refused
      | none =>
        match ← findNamed env parsed.name with
        | .ok (some s) =>
          follow
              { name := s.name, connect := watchConnect env s, again := Client.reach s.id,
                refused := say env }
        | .ok none =>
          noSession env parsed.name
        | .error refusal =>
          return refusal

private def discardShown (env : Env) (s : Names.Ref) (shown : ByteArray) : IO Unit := do
  let discarded ←
    try
      Paths.withSessionLockBy s.id ((← monotonicMs) + Linger.App.client.heldNameMs) do
          if (← Resume.readCkpt s.id).map (·.data) == some shown.data then
            Resume.dropCkpt s.id
      pure none
    catch err =>
      pure (some err.toString)
  if let some why := discarded then
    sayFresh env s!"session '{s.name}' was seen but not discarded: {why}"

private def runVisit (env : Env) (s : Names.Ref) (shown : ByteArray) (vt : Terminal.Vt.Vt)
    (status : Linger.Display.Status.Status) (steps : List Linger.App.Visit.Step) :
    IO (Option Went) := do
  let mut result : Went := .ok .left
  for step in steps do
    match step with
    | .resume =>
      return none
    | .show =>
      let viewed ←
        match env.tty with
        | some tty =>
          Except.ok <$> tty.view s.name vt (hold := steps == [.show])
        | none =>
          Client.viewSaved s.name vt status
      if let .error signal := viewed then
        return some (.error signal)
    | .tell outcome =>
      result := .ok (.ended (.program outcome))
    | .discard =>
      discardShown env s shown
  return some result

private def visitOffline (env : Env) (s : Names.Ref) (readOnly : Bool) :
    IO (Except String (Except (Answer × Os.Found ByteArray) (Option Went))) := do
  let entered ← IO.mkRef false
  let read :
    Except String
      (List Linger.App.Visit.Step × Except IO.Error (Option (List UInt8)) × Os.Found ByteArray)
    ←
    try
      let visit := do
        entered.set true
        let record ← (Record.load s.id).toBaseIO
        let viewer : Linger.App.Visit.Viewer :=
          if readOnly then .watcher else if env.tty.isNone then .typist else .agent
        let steps := Linger.App.client.visit viewer record.toOption.join
        if steps == [.resume] then
          return .ok (steps, record, .missing)
        return .ok (steps, record, ← Resume.lookCkpt s.id)
      if ← s.holdsClaim then
        visit
      else
        Paths.withSessionLock s.id visit
    catch err =>
      if ← entered.get then
        throw err
      pure (.error err.toString)
  let (steps, record, file) ←
    match read with
    | .ok found =>
      pure found
    | .error why =>
      return .error why
  if steps == [.resume] then
    return .ok (.ok none)
  let status := Linger.Display.listing.rowStatus (savedRow record).1
  match Linger.App.client.recover false file, file with
  | .resume ck, .found shown =>
    return .ok (.ok (← runVisit env s shown ck.vt status steps))
  | .refuse answer, _ =>
    return .ok (.error (answer, file))
  | _, _ =>
    return .ok (.error (.notFound, .missing))

private def nameFree (s : Names.Ref) : IO Bool := do
  try
    Paths.withSessionLock s.id (pure ())
    return true
  catch _ =>
    return false

private def endedMeanwhile (env : Env) (s : Names.Ref) (readOnly : Bool) : IO (Option Went) := do
  let deadline := (← monotonicMs) + Linger.App.client.heldNameMs
  let waiting := { ← Client.Waiting.quietly (some deadline) with left := env.left }
  repeat
    let free ← nameFree s
    let mut told : Option Went := none
    match Linger.Session.Record.settled (← Record.load s.id) with
    | some (some (.program outcome)) =>
      told := some (.ok (.ended (.program outcome)))
      if free then
        if let .ok visited← visitOffline env s readOnly then
          return visited.toOption.join <|> told
    | some (some (.saved signal)) =>
      return some (.ok (.ended (.saved signal)))
    | _ =>
      if free then
        return none
    if ← listens s then
      return told
    unless ← waiting.again do
      return told
  return none

private def attachReached (env : Env) (s : Names.Ref) (mode : Linger.Session.Mode)
    (attached : UInt32 → IO Went) : Reached → IO (Option (Except String (Except Found Went)))
  | .spoken fd _ => do
    let ended ← attached fd
    let went ←
      if ended matches .ok .lost then
        pure ((← endedMeanwhile env s (mode == .readOnly)).getD ended)
      else
        pure ended
    if let .ok .unanswered := went then
      return some (.error s!"session '{s.name}' closed the attach before it let it in")
    return some (.ok (.ok went))
  | .refused fields => do
    say env (Linger.App.client.refusal s.name fields)
    return some (.ok (.error .refused))
  | .unheard why => do
    say env s!"session '{s.name}' did not say which wire level it speaks ({why})"
    return some (.ok (.error .refused))
  | .gone => pure none
  | .left => pure (some (.ok (.ok (.ok .left))))

private def attachAtOnce (env : Env) (s : Names.Ref) (waiting : Client.Waiting)
    (reach : Env → Client.Waiting → IO Reached) (line : IO (Except Os.Connect.Failure UInt32)) :
    IO (Option (Reached × Went)) := do
  let reached ← IO.mkRef (none : Option (Except IO.Error Reached))
  let taken ← IO.mkRef false
  let over ← IO.mkRef false
  let (ours, theirs) ← socketPair
  let raw (say : Said → IO Unit) (said : Said) : IO Unit := do
    unless ← over.get do
      say { said with fresh := true }
  let there :=
    { env with
      say := raw env.say, tell := raw env.tell, left := some theirs }
  let waiting := { ← there.waits s.id s.name with due := waiting.due }
  let started ←
    (Os.Shell.dedicated "the attach's wait for its session's daemon" do
          reached.set (some (← (reach there waiting).toBaseIO))
          discard <| (shutWrite theirs).toBaseIO).toBaseIO
  let .ok thread := started
    |
    close ours
    close theirs
    return none
  let view : IO (Except Os.Connect.Failure UInt32) := do
    if ← taken.get then
      return ← Client.reach s.id
    match ← reached.get with
    | none =>
      return .error .busy
    | some (.ok (.spoken fd _)) =>
      taken.set true
      return .ok fd
    | some _ =>
      return .error .missing
  let ended ←
    (Client.attach s.name
          { view, line := some line,
            ready := do
              return if ← taken.get then none else some ours }
          (attentionSample s.name) false (unsentSaid env s.name)).toBaseIO
  over.set true
  close ours
  discard <| IO.wait thread
  close theirs
  let reached := (← reached.get).getD (.ok .gone)
  if let .ok (.spoken fd _) := reached then
    unless ← taken.get do
      close fd
  let went ← IO.ofExcept ended
  if went matches .error _ | .ok .left | .ok .detached then
    return some (.left, went)
  return some (← IO.ofExcept reached, went)

private def lineOn (env : Env) (s : Names.Ref) (act : Act) :
    IO (Except Linger.App.Send.Heard UInt32) := do
  let waiting ← env.waits s.id s.name
  let mut reached := false
  repeat
    match ← Client.openLine s.id with
    | .ok fd =>
      return .ok fd
    | .error failure =>
      if Client.queued failure then
        unless ← waiting.again do
          break
      else if reached then
        return .error (.refused (noKeyboard s.name))
      else
        match ← reachOn env s act waiting with
        | .spoken fd fields =>
          close fd
          if endedIn fields then
            break
          reached := true
        | .refused fields =>
          return .error (.refused (Linger.App.client.refusal s.name fields))
        | .unheard why =>
          return .error
              (.refused s!"session '{s.name}' did not say which wire level it speaks ({why})")
        | .gone | .left =>
          break
  return .error .gone

private def typeAt (env : Env) (s : Names.Ref) (act : Act) (text : Option ByteArray) :
    IO (Nat × Linger.App.Send.Heard) := do
  match ← lineOn env s act with
  | .error heard =>
    return ((text.map (·.size)).getD 0, heard)
  | .ok line =>
    try
      match ← Client.typeOn line text (← env.waits s.id s.name (asked := true)) with
      | (total, some count) =>
        return (total, .typed count)
      | (total, none) =>
        let ended := Linger.Session.Record.settled (← Record.load s.id) matches some (some _)
        return (total, if ended then .gone else .cut)
    finally
      close line

private def attachSpoken (env : Env) (s : Names.Ref) (mode : Linger.Session.Mode)
    (command : List String) (waiting : Client.Waiting)
    (spoke : Env → List (String × String) → IO Unit) :
    IO (Option (Except String (Except Found Went))) := do
  let ending ← IO.mkRef false
  let reach (env : Env) (waiting : Client.Waiting) : IO Reached := do
    let reached ← reachOn env s (.attach mode command) waiting
    if let .spoken _ fields := reached then
      ending.set (endedIn fields)
      spoke env fields
    return reached
  let types := mode == .writable
  if types && env.tty.isNone then
    if let some (reached, went)←
        Client.onKeyboard s.id fun line => line.bindM (attachAtOnce env s waiting reach) then
      if reached matches .left then
        return some (.ok (.ok went))
      let env := { env with say := fun said => env.say { said with fresh := true } }
      return ← attachReached env s mode (fun _ => pure went) reached
  let attached (fd : UInt32) : IO Went := do
    Client.beginningWith fd (Client.reach s.id) fun view => do
        let keyless (line : Option (IO (Except Os.Connect.Failure UInt32))) : IO Bool := do
          if line.isSome || (← ending.get) then
            return false
          return !(Linger.Session.Record.settled (← Record.load s.id) matches some (some _))
        let refused : Went := .ok (.refused (noKeyboard s.name).toUTF8.toList)
        if let some tty := env.tty then
          if types then
            if ← Client.onKeyboard s.id keyless then
              return refused
          let quiet := { env with say := fun _ => pure () }
          let mirror : Watched :=
            { name := s.name, connect := watchConnect quiet s, again := Client.reach s.id,
              final := finalScreen s }
          let type (left : UInt32) (bytes : List UInt8) : IO (Nat × Linger.App.Send.Heard) :=
            typeAt { quiet with left := some left } s (.deliver bytes) (some bytes.toByteArray)
          return .ok
              (← tty.attach s.name { view } mode (if types then some type else none) (some mirror))
        let attach (line : Option (IO (Except Os.Connect.Failure UInt32))) : IO Went :=
          Client.attach s.name { view, line } (attentionSample s.name) (!types)
            (unsentSaid env s.name)
        if types then
          Client.onKeyboard s.id fun line => do
              if ← keyless line then
                pure refused
              else
                attach line
        else
          attach none
  attachReached env s mode attached (← reach env waiting)

def endSays (name : String) : Linger.Session.Attach.End → String
  | .left | .detached => s!"detached from '{name}'"
  | .ended (.saved signal) =>
    s!"session '{name}' was saved when signal {signal} stopped its daemon; attach to resume it"
  | .ended (.program outcome) => ended (.outcome outcome)
  | .ended .dismissed => ended (.outcome .unknown)
  | .refused why => Client.replyText "attach refused" why
  | .unanswered | .lost => s!"connection lost for '{name}'"
where ended (ending : Client.Ending) : String := s!"session '{name}' ended ({ending.describe})"

private def attachEnded (env : Env) (name : String) (result : Except Found Went) : IO Found := do
  match result with
  | .error found =>
    return found
  | .ok (.error signal) =>
    try
      sayFresh env s!"signal {signal} stopped the attach; detached from '{name}'"
    catch _ =>
      pure ()
    return .stopped signal
  | .ok (.ok why) =>
    try
      sayFresh env (endSays name why)
    catch err =>
      unless why matches .ended (.saved _) do
        throw err
    return Linger.App.client.attachFound why

private def heldWaits (s : Names.Ref) (deadline : Nat) : IO Bool := do
  match ← Paths.heldMove (← Paths.socketPath s.id) (← Paths.daemonLockPath s.id) deadline with
  | .wait =>
    discard <| nap deadline 20
    return true
  | _ =>
    listens s

private def attachLooks (env : Env) (s : Names.Ref) (mode : Linger.Session.Mode) (cmd : List String)
    (began : IO.Ref (Option (UInt32 × String × Option UInt32))) : IO Found := do
  let waiting ← env.waits s.id s.name
  let spoke (env : Env) (info : List (String × String)) : IO Unit := do
    if (← began.get) matches some (_, _, some _) then
      sayMoved env s info
      endBegan began
  let mut heldSince : Option Nat := none
  let mut handed := false
  repeat
    let attached : Except String (Except Found Went) ←
      match ← attachSpoken env s mode cmd waiting spoke with
      | some attached =>
        if attached matches .error _ then
          handed := true
        pure attached
      | none =>
        if mode == .readOnly then
          match ← visitOffline env s true with
          | .error why =>
            pure (.error why)
          | .ok (.ok (some went)) =>
            pure (.ok (.ok went))
          | .ok (.ok none) =>
            (.ok ∘ .error) <$> refused env s .notDone (← Resume.lookCkpt s.id)
          | .ok (.error (answer, ckpt)) =>
            (.ok ∘ .error) <$> refused env s answer ckpt
        else
          adoptPane env s.name cmd
          match ← (visitOffline env s false).toBaseIO with
          | .ok (.error why) =>
            pure (.error why)
          | .ok (.ok (.ok (some went))) =>
            pure (.ok (.ok went))
          | _ =>
            let lookAgain : IO (Option Went) := do
              match ← (visitOffline env s false).toBaseIO with
              | .ok (.ok (.ok (some went))) =>
                pure (some went)
              | _ =>
                pure none
            match ← connectUpsert env s cmd began lookAgain with
            | .ok () =>
              continue
            | .error result =>
              pure (.ok result)
    match attached with
    | .ok result =>
      return ← attachEnded env s.name result
    | .error why =>
      let first := heldSince.getD (← monotonicMs)
      heldSince := some first
      let deadline := first + Linger.App.client.heldNameMs
      let mut looking := true
      while looking do
        if deadline ≤ (← monotonicMs) then
          (if handed then sayFresh else say) env why
          return ← attachEnded env s.name (.error .refused)
        if ← nameFree s then
          looking := false
        else if ← listens s then
          discard <| nap deadline 20
          looking := false
        else
          unless ← heldWaits s deadline do
            (if handed then sayFresh else say) env why
            return ← attachEnded env s.name (.error .refused)
  return .refused

private def cmdAttach (env : Env) (s : Names.Ref) (mode : Linger.Session.Mode) (cmd : List String) :
    IO Found := do
  let began ← IO.mkRef (none : Option (UInt32 × String × Option UInt32))
  try
    attachLooks env s mode cmd began
  finally
    if let some (_, report, _)← began.get then
      discard <| takeTicket report
      endBegan began

private def reachWord (info : List (String × String)) : Option String :=
  some (Linger.App.client.reach Linger.App.cli.build info).word

private def tellSwept (env : Env) (told : Names.Told) : IO Unit := do
  let state ← Paths.stateDir
  for (name, id) in told.relinked do
    env.tell { text := Linger.App.Recovery.relinked name id state }
  for id in told.orphans do
    env.tell { text := Linger.App.Recovery.orphaned id state }
  for (write, why) in told.failed do
    env.tell { text := Linger.App.Recovery.writeFailed write state why }
  unless told.left.isEmpty do
    env.tell { text := Linger.App.Recovery.writesLeft told.left }
  for (name, why) in told.unread do
    env.tell { text := (Linger.App.client.unresolved name state why).2 }

private def cmdList (env : Env) (porcelain : Bool)
    (remotes : List (String × Linger.Target.Remote.Transport)) : IO Reply := do
  let ((locals, _), remote) ←
    if remotes.isEmpty then
      pure (← localRows (reach := reachWord), (.ok #[] : Except UInt8 (Array Listed)))
    else
      do
        let listing := localRows (reach := reachWord)
        match ← (Os.Shell.dedicated "the listing of local sessions" listing).toBaseIO with
        | .error _ =>
          let locals ← listing
          pure (locals, ← listRemotes env.client remotes.toArray)
        | .ok task =>
          try
            let remote ← listRemotes env.client remotes.toArray
            let locals ← IO.ofExcept (← IO.wait task)
            pure (locals, remote)
          finally
            discard <| IO.wait task
  let remote ←
    match remote with
    | .ok outputs =>
      pure outputs
    | .error signal =>
      return { found := .stopped signal }
  let mut hosts : List (String × Option (List Serve.Record)) := []
  for ((host, _), output) in remotes.zip remote.toList do
    match output with
    | .records records =>
      hosts := hosts ++ [(host, some records)]
    | .refused =>
      say env (Serve.Remote.refusal host)
      hosts := hosts ++ [(host, none)]
    | .silent errors =>
      for line in Linger.App.Serve.remote.unheard host errors do
        say env line
      hosts := hosts ++ [(host, none)]
  let (listed, found) := Linger.App.Serve.remote.listing hosts
  let rows := locals ++ listed.map Linger.Display.Listing.Record.fields
  let sockets ← Paths.listSocketNames
  let checkpoints ← Paths.listCkptNames
  let endings ← Paths.listRecordNames
  let table ← Names.read
  let records : Linger.Session.Records :=
    { sockets := sockets.map (·.name), checkpoints := checkpoints.map (·.name),
      endings := endings.map (·.name), entries := table.flatMap fun (name, id) => [name, id] }
  let shown := Shown.rows porcelain (rows ++ (← env.source.rows records))
  return { found, shown, after := tidy (table.map (·.2)) (told := tellSwept env) }

private def remoteShown (request : Request) (host : String) (shows : Serve.Shows) : Shown :=
  match request with
  | .capture .. =>
    match shows.data?.bind (Serve.Base64.decode ·.toList) with
    | some bytes => .bytes (ByteArray.mk bytes.toArray)
    | none => .nothing
  | .list (.named porcelain _) =>
    .rows porcelain
      (((shows.records?.getD []).filterMap (Serve.Remote.record host)).map
        Linger.Display.Listing.Record.fields)
  | _ => .nothing

private def remoteReply (env : Env) (request : Request) (host : String)
    (asked : Linger.App.Remote.Asked) : IO Reply := do
  if let some (found, says) := asked.gaveUp host then
    for line in says do
      say env line
    return { found }
  match asked.heard with
  | .answered answer shows =>
    for line in Linger.App.Serve.remote.said host shows do
      say env line
    return { found := Linger.App.Serve.remote.found answer shows,
             shown := remoteShown request host shows }
  | .refused =>
    say env (Serve.Remote.refusal host)
    return { found := .refused }
  | .silent =>
    for line in Linger.App.Serve.remote.unheard host asked.errors do
      say env line
    return { found := .refused }

private def remoteAttach (env : Env) (remote : Remote) (transport : Linger.Target.Remote.Transport)
    (readOnly : Bool) (name host : String) (command : List String) : IO Found := do
  let target := s!"{name}@{host}"
  let bridged ←
    match env.tty.bind (·.looks) with
    | some looks =>
      Linger.App.Remote.tableBridge transport remote.terminal env.client name readOnly looks
          (env.tty.bind (·.asks)) Linger.App.Serve.remote.answerMs
    | none =>
      Linger.App.Remote.bridge transport remote.terminal env.client name command
          (env.tty.bind (·.asks)) Linger.App.Serve.remote.answerMs
  match bridged with
  | .error asked =>
    return (← remoteReply env (.attach readOnly target command) host asked).found
  | .ok bridge =>
    let mode : Linger.Session.Mode := if readOnly then .readOnly else .writable
    let kept ← IO.mkRef 0
    let went ←
      try
        Client.beginningWith bridge.fd (pure (.error .missing)) fun view =>
            Client.beginningWith bridge.line (pure (.error .missing)) fun line =>
              match env.tty with
              | some tty => Except.ok <$> tty.attach target { view } mode none none
              | none =>
                Client.attach target { view, line := if readOnly then none else some line }
                  (attentionSample target) readOnly fun count => kept.set count
      catch err =>
        discard bridge.join
        throw err
    let (asked, unwritten) ← bridge.join
    let unsent := (← kept.get) + unwritten
    if unsent > 0 then
      unsentSaid env target unsent
    let found ← attachEnded env target (.ok went)
    match went, asked.heard with
    | .error signal, _ =>
      return .stopped signal
    | _, .answered answer shows =>
      return Linger.App.Serve.remote.found answer shows
    | _, _ =>
      return found

private def remoteRequest (env : Env) (request : Request) (name host : String) : IO Reply := do
  let some remote := env.remote |
    do
      say env s!"no transport reaches '{Linger.Target.Remote.scrub host}': this caller runs none"
      return { found := .refused }
  let transport := Linger.Target.Remote.transportFor (← remote.config) host
  match request, env.input with
  | .attach readOnly _ command, _ =>
    return { found := ← remoteAttach env remote transport readOnly name host command }
  | .send _ .stdin, none =>
    remoteReply env request host
        (←
          Linger.App.Remote.stream transport remote.terminal env.client name (read stdinFd 65536)
              Linger.App.Serve.remote.answerMs)
  | _, input =>
    match Linger.App.Serve.remote.call request name ((input.map (·.toList)).getD []) with
    | some (method, params) =>
      let told ← IO.mkRef false
      let pending : IO Unit := do
        unless ← told.get do
          told.set true
          let said :=
            match request.op with
            | .wait => none
            | .kill => Linger.App.client.killSays s!"{name}@{host}" .asked
            | _ => some (Linger.App.client.waitingSays s!"{name}@{host}" true)
          if let some text := said then
            env.tell { text }
      remoteReply env request host
          (←
            Linger.App.Remote.ask transport remote.terminal env.client method params
                Linger.App.Serve.remote.answerMs Linger.App.Serve.remote.deadMs pending)
    | none =>
      say env s!"no method of linger serve performs this on '{Linger.Target.Remote.scrub host}'"
      return { found := .invalid }

def attachNeedsEscapes : String :=
  "attach needs a terminal that takes escape sequences, and TERM=dumb names one that takes none \
    (use `linger capture` to read a session's screen or `linger send` to type into it)"

private def withTarget (env : Env) (request : Request) (target : String)
    (localAction : String → IO Reply) : IO Reply := do
  match Linger.Target.Remote.parseTarget target with
  | none =>
    return { found := ← invalidTarget env }
  | some parsed =>
    let interactive := request.op == .attach && env.tty.isNone
    if interactive && (!(← stdinIsTty) || !(← (← IO.getStdout).isTty)) then
      throw
          (IO.userError
            "attach needs terminal input and output (use `start`, `resume` or `send` for scripting)")
    if interactive then
      unless Linger.Os.Env.escapes true (← IO.getEnv "TERM") do
        throw (IO.userError attachNeedsEscapes)
    match parsed.host with
    | none =>
      localAction parsed.name
    | some host =>
      remoteRequest env request parsed.name host

private def withSession (env : Env) (request : Request) (target : String)
    (localAction : Names.Ref → IO Reply) : IO Reply :=
  withTarget env request target fun name => do
    match ← findNamed env name with
    | .ok (some s) =>
      localAction s
    | .ok none =>
      return { found := ← noSession env name }
    | .error found =>
      return { found }

private def present (env : Env) (s : Names.Ref) : IO Bool := do
  if ← listens s then
    return true
  for path in [← Paths.ckptPath s.id, ← Paths.recordPath s.id, ← Paths.finalPath s.id] do
    if ← Paths.thereAt path then
      return true
  return (← env.source.row s.name).isSome

private def withNew (env : Env) (request : Request) (target : String)
    (localAction : Names.Ref → IO Reply) : IO Reply :=
  withTarget env request target fun name => do
    if (Linger.Target.Name.fresh name).isNone then
      match ← findNamed env name with
      | .ok (some s) =>
        if ← present env s then
          localAction s
        else
          return { found := ← invalidTarget env }
      | .ok none =>
        return { found := ← invalidTarget env }
      | .error found =>
        return { found }
    else
      match ← findNamed env name with
      | .ok (some s) =>
        localAction s
      | .error found =>
        return { found }
      | .ok none =>
        let s ← Names.claim name
        try
          localAction s
        finally
          if ← s.letGo then
            Names.dropOwn s.id

private def reply (action : IO Found) : IO Reply := do
  return { found := ← action }

private def requestStatus (env : Env) (name : String) (result : Client.Drained) : IO Found := do
  match result with
  | .done =>
    return .done
  | .refused why =>
    say env why
  | .lost why =>
    say env s!"{why} for '{name}'"
  | .exited ending =>
    say env s!"session '{name}' ended before the request completed ({ending.describe})"
  | .silent =>
    say env s!"no answer from '{name}'"
  return .refused

private def askLive (env : Env) (s : Names.Ref) (m : Msg) (sink : ByteArray → IO Unit := unshown)
    (again : IO Unit := pure ()) (ended : Bool := false) : IO (Option Client.Drained) := do
  let waiting ← env.waits s.id s.name
  let mut lost := false
  repeat
    match ← meet s.id waiting with
    | .gone | .left =>
      return none
    | .refused why =>
      return some (.refused s!"{why} for '{s.name}'")
    | .answered fd fields =>
      let answer ←
        try
          if endedIn fields && !ended then
            pure none
          else
            some <$> Client.oneShotOn fd m sink (← env.waits s.id s.name (asked := true))
        finally
          close fd
      if answer matches some (.lost _) && !lost then
        lost := true
        again
      else
        return answer
  return none

private def requireLive (env : Env) (s : Names.Ref) (m : Msg) : IO Found := do
  match ← askLive env s m with
  | some answer =>
    requestStatus env s.name answer
  | none =>
    noSession env s.name

private def cmdSend (env : Env) (s : Names.Ref) (act : Act) (text : Option ByteArray) : IO Found :=
  do
  let (total, heard) ← typeAt env s act text
  for why in Linger.App.client.sendSays s.name total heard do
    say env why
  return Linger.App.client.send total heard

private inductive Captured where
  | session (bytes : List UInt8)
  | refusal (found : Found) (why : String)

private def runHolding (s : Names.Ref) (plan : List Linger.App.Capture.Step)
    (run : Linger.App.Capture.Step → IO Unit) : IO Unit := do
  for phase in Linger.App.client.phases plan do
    match phase with
    | .locked inside =>
      Paths.withSessionLock s.id (inside.forM run)
    | .unlocked step =>
      run step

private inductive Offline where
  | read (found : Found)
  | held (why : String)

private def readOffline (env : Env) (s : Names.Ref) (render : Terminal.Vt.Vt → List UInt8)
    (sink : ByteArray → IO Unit) : IO Offline := do
  let files ← IO.mkRef ((.missing, .missing) : Os.Found ByteArray × Os.Found ByteArray)
  let shown ← IO.mkRef (Captured.refusal .missing (← refusalText s .missing))
  let found ← IO.mkRef Found.unknown
  let entered ← IO.mkRef false
  try
    runHolding s Linger.App.client.capture fun step => do
        entered.set true
        match step with
        | .load =>
          match ← Resume.lookCkpt s.id with
          | .missing =>
            files.set (.missing, ← Resume.lookFinal s.id)
          | saved =>
            files.set (saved, .missing)
        | .render =>
          let (saved, final) ← files.get
          let says (file : Linger.App.Capture.File) : IO String := do
            match file with
            | .checkpoint =>
              refusalText s saved
            | .finalScreen =>
              return Linger.App.client.unloaded .finalScreen s.name (← Paths.finalPath s.id) final
          match Linger.App.client.shows saved final with
          | .screen vt =>
            shown.set (.session (render vt))
          | .missing =>
            shown.set (.refusal .missing (← refusalText s .missing))
          | .damaged file =>
            shown.set (.refusal .refused (← says file))
          | .unread file _ =>
            shown.set (.refusal .unknown (← says file))
        | .write =>
          match ← shown.get with
          | .session bytes =>
            sink (ByteArray.mk bytes.toArray)
            found.set .done
          | .refusal .missing why =>
            say env (if (← env.source.row s.name).isSome then paneLine s.name else why)
            found.set .missing
          | .refusal said why =>
            say env why
            found.set said
        | .acquire | .release =>
          pure ()
  catch err =>
    if ← entered.get then
      throw err
    return .held err.toString
  return .read (← found.get)

private def cmdRead (env : Env) (s : Names.Ref) (m : Msg) (render : Terminal.Vt.Vt → List UInt8) :
    IO Reply := do
  let out ← IO.mkRef ByteArray.empty
  let sink (bytes : ByteArray) : IO Unit := out.modify (· ++ bytes)
  let mut heldSince : Option Nat := none
  repeat
    out.set ByteArray.empty
    if let some answer← askLive env s m sink (again := out.set ByteArray.empty) (ended := true) then
      unless answer matches .exited _ do
        let found ← requestStatus env s.name answer
        if answer matches .lost _ then
          out.set ByteArray.empty
        return { found, shown := .bytes (← out.get) }
    out.set ByteArray.empty
    match ← readOffline env s render sink with
    | .read found =>
      return { found, shown := .bytes (← out.get) }
    | .held why =>
      let now ← monotonicMs
      let first := heldSince.getD now
      heldSince := some first
      let deadline := first + Linger.App.client.heldNameMs
      let waits ←
        if deadline ≤ now then
          pure false
        else
          heldWaits s deadline
      unless waits do
        say env s!"no answer for '{s.name}': {why}"
        return { found := .unknown, shown := .bytes ByteArray.empty }

private def endingLine (name : String) : Linger.Session.Ending → Option String
  | .program (.exited _) => none
  | .dismissed => some s!"no session '{name}': a kill discarded what it kept"
  | .program outcome => some s!"session '{name}' ended ({(Client.Ending.outcome outcome).describe})"
  | .saved signal =>
    some
      s!"session '{name}' was saved when signal {signal} stopped its daemon; `linger resume \
          {name}` runs it again"

private def sayEnding (env : Env) (name : String) (ending : Linger.Session.Ending) : IO Unit := do
  if let some line := endingLine name ending then
    say env line

private def keptLine (name : String) : Linger.App.Kept → Option String
  | .save none =>
    some s!"session '{name}' ended (outcome unknown); `linger resume {name}` runs it again"
  | .pane => some (paneLine name)
  | .nothing false => some s!"no session '{name}'"
  | kept => kept.answer.bind (endingLine name)

private def keptOf (env : Env) (s : Names.Ref) (record : Option (List UInt8)) :
    IO Linger.App.Kept := do
  let checkpoint ← Paths.thereAt (← Paths.ckptPath s.id)
  let final ← Paths.thereAt (← Paths.finalPath s.id)
  match Linger.App.client.kept record checkpoint final false with
  | .nothing false =>
    return Linger.App.client.kept record checkpoint final (← env.source.row s.name).isSome
  | kept =>
    return kept

private inductive Unanswered where
  | held (why : String)
  | kept (kept : Linger.App.Kept)

private def unanswered (env : Env) (s : Names.Ref) (deadline : Option Nat) : IO Unanswered := do
  let record ← Record.load s.id
  if (Linger.Session.Record.settled record).isSome then
    return .kept (← keptOf env s record)
  let read : IO (Except IO.Error Linger.App.Kept) := (Record.load s.id >>= keptOf env s).toBaseIO
  let loaded ←
    try
      match deadline with
      | some due =>
        Paths.withSessionLockBy s.id due read
      | none =>
        Paths.withSessionLock s.id read
    catch err =>
      return .held err.toString
  return .kept (← IO.ofExcept loaded)

private def startOf (info : List (String × String)) : Option (String × String) :=
  (info.lookup "pid").map fun pid => (pid, (info.lookup "created").getD "")

private def hear (env : Env) (s : Names.Ref) (m : Msg) (waiting : Client.Waiting)
    (began : IO.Ref (Option (String × String))) : IO (Wait.Heard × String) := do
  match ← meet s.id waiting with
  | .left =>
    return (.silent, "")
  | .refused why =>
    return (.refused, s!"{why} for '{s.name}'")
  | .answered fd info =>
    let start := startOf info
    let first := (← began.get) <|> start
    began.set first
    if first != start then
      close fd
      return (.recorded (some (.program .unknown)),
          s!"session '{s.name}' ended (outcome unknown): a later one has its name")
    let ended ←
      try
        Client.oneShotOn fd m unshown { waiting with due := ← IO.mkRef none } (untilDone := false)
      finally
        close fd
    match ended with
    | .exited (.outcome outcome) =>
      return (.ended (.program outcome), "")
    | .exited (.saved signal) =>
      return (.ended (.saved signal), "")
    | .silent =>
      return (.silent, "")
    | .refused why =>
      return (.refused, why)
    | .done =>
      return (.refused, s!"no exit status from '{s.name}'")
    | .lost _ =>
      pure ()
  | .gone =>
    pure ()
  match ← unanswered env s none with
  | .kept kept =>
    return (.recorded kept.answer, (keptLine s.name kept).getD "")
  | .held why =>
    if ← lockHeld (← Paths.daemonLockPath s.id) then
      return (.elsewhere, why)
    return (.held, why)

private def cmdWait (env : Env) (m : Msg) (deadline : Option Nat) (s : Names.Ref) : IO Found := do
  let waiting ← env.waits s.id s.name (stopAt := deadline)
  let began ← IO.mkRef (none : Option (String × String))
  let mut heldSince : Option Nat := none
  repeat
    let (heard, why) ← hear env s m waiting began
    match Linger.App.client.wait deadline heldSince (← monotonicMs) heard with
    | .answer found =>
      match found, heard with
      | .late, _ =>
        say env s!"timed out waiting for '{s.name}'"
      | _, .ended ending =>
        sayEnding env s.name ending
      | _, .recorded _ =>
        unless why.isEmpty do
          say env why
      | _, .refused =>
        say env why
      | _, .held =>
        say env s!"no answer for '{s.name}': {why}"
      | _, _ =>
        pure ()
      return found
    | .again since =>
      heldSince := since
      if let some first := since then
        discard <| nap (first + Linger.App.client.heldNameMs) 20
      else if heard == .elsewhere then
        let next := (← monotonicMs) + Daemon.waitAgainMs
        discard <| nap (deadline.elim next (min next)) Daemon.waitAgainMs

private def waitNamed (env : Env) (m : Msg) (deadline : Option Nat) (name : String) : IO Found := do
  match ← findNamed env name with
  | .ok (some s) =>
    cmdWait env m deadline s
  | .ok none =>
    noSession env name
  | .error refusal =>
    return refusal

private def waitAll (env : Env) (m : Msg) (names : List String) (deadline : Option Nat) :
    IO Found := do
  if names.isEmpty then
    say env "wait names no session"
    return .invalid
  let some targets := names.mapM Linger.Target.Remote.parseTarget | invalidTarget env
  let mut found : Found := .done
  for target in targets do
    found ←
      match target.host with
      | none =>
        waitNamed env m deadline target.name
      | some host =>
        (·.found) <$> remoteRequest env (.wait names) target.name host
    if found == .late then
      return found
  return found

private def dropSaved (name : String) : IO Bool := do
  let final ← Resume.dropFinal name
  if ← Paths.thereAt (← Paths.ckptPath name) then
    Resume.dropCkpt name
    return true
  return final

private def discardSaved (name : String) : IO (Except String Bool) := do
  let discarded ←
    try
      Paths.withSessionLockBy name ((← monotonicMs) + Linger.App.client.heldNameMs) do
          return ← (dropSaved name).toBaseIO
    catch err =>
      return .error err.toString
  return .ok (← IO.ofExcept discarded)

private def dropKept (env : Env) (s : Names.Ref) : IO Kill.Discard := do
  let plan := Linger.App.client.discard (← keptOf env s (← Record.load s.id))
  match plan with
  | .save =>
    discard <| dropSaved s.id
    Record.save s.id (flush := true) .dismissed
  | .screen =>
    discard <| dropSaved s.id
  | .ending =>
    Record.save s.id (flush := true) .dismissed
  | .pane | .nothing =>
    pure ()
  return plan

private def discardKept (env : Env) (s : Names.Ref) : IO (Except String Kill.Discard) := do
  let discarded ←
    try
      Paths.withSessionLockBy s.id ((← monotonicMs) + Linger.App.client.heldNameMs) do
          return ← (dropKept env s).toBaseIO
    catch err =>
      return .error err.toString
  return .ok (← IO.ofExcept discarded)

private inductive Taken where
  | refused (why : String)
  | took (asked : Option (String × String))

private def tookOf (asked : Option (String × String)) : Client.Drained → Taken
  | .refused why => .refused why
  | _ => .took asked

private def askEnd (env : Env) (s : Names.Ref) (m : Msg) (held : IO Unit) : IO (Option Taken) := do
  match ← meet s.id { (← env.waits s.id s.name) with tell := held } with
  | .answered fd info =>
    try
      let ended ← Client.oneShotOn fd m unshown (← env.waits s.id s.name (asked := true))
      return some (tookOf (startOf info) ended)
    finally
      close fd
  | .refused why =>
    return some (.refused s!"{why} for '{s.name}'")
  | .gone | .left =>
    return none

private def look (id : String) (asked : Option (String × String)) (due : Option Nat) :
    IO Kill.Heard := do
  if
      ←
        (try
            Paths.withSessionLock id (pure true)
          catch _ =>
            pure false) then
    return .free
  let some start := asked | return .held
  match ← Client.reach id with
  | .error _ =>
    return .held
  | .ok fd =>
    try
      let waiting ← Client.Waiting.quietly due (some id)
      match ← askInfo fd waiting with
      | .error _ =>
        return .held
      | .ok info =>
        if startOf info != some start then
          return .newer
        match ← Client.oneShotOn fd .wait unshown waiting (untilDone := false) with
        | .exited ending =>
          let heard := Linger.App.client.killHears (endingTold ending)
          if heard == .asked then
            Client.awaitClosed fd waiting
          return heard
        | .silent =>
          return .asked
        | .lost _ =>
          if due.isNone then
            discard <| nap ((← monotonicMs) + Daemon.waitAgainMs) Daemon.waitAgainMs
          return .asked
        | _ =>
          return .held
    finally
      close fd

private def cmdKill (env : Env) (m : Msg) (s : Names.Ref) : IO Found := do
  let told ← IO.mkRef ([] : List Kill.Heard)
  let waits (heard : Kill.Heard) : IO Unit := do
    unless (← told.get).contains heard do
      told.modify (heard :: ·)
      if let some text := Linger.App.client.killSays s.name heard then
        env.tell { text }
  match ← askEnd env s m (waits .held) with
  | some (.refused why) =>
    say env why
    return .refused
  | some (.took asked) =>
    let mut due := some ((← monotonicMs) + tellMs)
    repeat
      let heard ← look s.id asked due
      match Linger.App.client.kill heard with
      | .answer found =>
        if let some text := Linger.App.client.killSays s.name heard then
          say env text
        if heard == .free then
          discard <| discardSaved s.id
        return found
      | .again =>
        let now ← monotonicMs
        if due.any (· ≤ now) then
          waits heard
        due := if (← told.get).contains heard then none else some (due.getD (now + tellMs))
        pause 20
    return .unknown
  | none =>
    match ← discardKept env s with
    | .ok .pane =>
      if ← env.source.dismiss s.name ((← monotonicMs) + Linger.App.client.heldNameMs) then
        return .done
      noSession env s.name
    | .ok .nothing =>
      noSession env s.name
    | .ok plan =>
      return plan.found
    | .error why =>
      say env why
      return .refused

private def held (id : String) (waiting : Client.Waiting) : IO Bool := do
  match ← heardOf id waiting with
  | some .nobody =>
    Paths.thereAt (← Paths.ckptPath id)
  | some .ended =>
    let deadline := (← monotonicMs) + Linger.App.client.heldNameMs
    repeat
      let holds ← lockHeld (← Paths.daemonLockPath id)
      if ← Paths.thereAt (← Paths.ckptPath id) then
        return true
      unless holds && (← nap deadline 20) do
        break
    return false
  | _ =>
    return true

private def unrenamable (env : Env) (s : Names.Ref) (new : String) : IO (Option String) := do
  match ← reachOn env s (.rename new) (← env.waits s.id s.name) with
  | .spoken fd _ =>
    close fd
    return none
  | .refused fields =>
    return some (Linger.App.client.refusal s.name fields)
  | .unheard why =>
    throw (IO.userError s!"{why}, so the session cannot be renamed")
  | .gone | .left =>
    return none

private def renameTries : Nat := 3

private def cmdRename (env : Env) (new old : String) : IO Found := do
  let valid := (Linger.Target.Name.fresh new).isSome
  let refusal ← IO.mkRef (none : Option String)
  let unresolved ← IO.mkRef (none : Option (String × Linger.Session.Names.Unread))
  let mut outcome : Option Linger.Session.Names.Rename.Plan := none
  for _ in [0:renameTries] do
    refusal.set none
    let seen ← Names.readAll
    let leadsIn : String → IO (Option String) := fun name => do
      match ← Names.lookupRead seen name with
      | .leads id =>
        return id
      | .unread _ =>
        return none
    let oldId ← leadsIn old
    let newId ←
      if valid then
        leadsIn new
      else
        pure none
    let oldHeld ←
      match oldId with
      | some id =>
        held id (← env.waits id old)
      | none =>
        pure false
    let newHeld ←
      match newId with
      | some id =>
        if oldId == some id then
          pure true
        else
          held id (← env.waits id new)
      | none =>
        pure false
    let older ←
      if valid && oldHeld && !newHeld then
        oldId.mapM fun id => do
            let said ← unrenamable env { name := old, id } new
            refusal.set said
            return said.isSome
      else
        pure none
    outcome ←
      Names.withLock do
          let table ← Names.read
          let read ← Names.readAll
          let oldNow ← Names.lookupRead read old
          let newNow ←
            if valid then
              Names.lookupRead read new
            else
              pure (.leads none)
          let unread :=
            [(old, oldNow), (new, newNow)].findSome? fun (name, found) =>
              match found with
              | .unread why => some (name, why)
              | .leads _ => none
          if let some named := unread then
            unresolved.set (some named)
            return some (.refuse .missing)
          unless oldNow == .leads oldId && newNow == .leads newId do
            return none
          match Linger.Session.names.renamePlan valid oldHeld (older.getD false) newHeld, oldId with
          | .move, some id =>
            let place : IO Bool :=
              if (table.lookup old).isSome then Names.move old new else Names.create new id
            let placed ←
              match newId with
              | some free =>
                Paths.withSessionLockBy free ((← monotonicMs) + Linger.App.client.heldNameMs) do
                    let bound := (← monotonicMs) + Linger.Session.process.replyMs
                    if ← held free (← Client.Waiting.quietly (some bound) (some free)) then
                      return false
                    Names.replace new free (table.lookup new).isSome place
              | none =>
                place
            unless placed do
              return some (.refuse .taken)
            let after := Linger.Session.names.rename table old new id
            unless
              Linger.Session.names.resolve (← Names.read) new ==
                Linger.Session.names.resolve after new do
              throw (IO.userError s!"the names changed while '{old}' was renamed '{new}'")
            discard <| (Names.writeRecord id new).toBaseIO
            return some Linger.Session.Names.Rename.Plan.move
          | .move, none =>
            return some (.refuse .missing)
          | plan, _ =>
            return some plan
    if outcome.isSome then
      break
  if let some (name, why)← unresolved.get then
    return ← unresolvedFound env name why
  let some plan :=
    outcome | throw (IO.userError s!"the names changed while '{old}' was renamed '{new}'")
  match plan with
  | .move =>
    return .done
  | .refuse .invalid =>
    say env s!"invalid session name '{new}' (use {Paths.nameRule})"
    return .invalid
  | .refuse .missing =>
    noSession env old
  | .refuse .taken =>
    say env s!"session '{new}' exists, and rename replaces no session"
    return .refused
  | .refuse .older =>
    if let some said← refusal.get then
      say env said
    return .refused

private def namedHeard (env : Env)
    (listing : List (List (String × String)) × List (String × Linger.Session.Record))
    (name : String) : IO (Except Found (Linger.App.Named.Heard × String)) := do
  let listed := fun (rows, gone) =>
    ((rows.find? (·.lookup "name" == some name)).map .listed) <|>
      (gone.lookup name).map fun record =>
        let ending := Linger.Session.store.writeRecord record
        .recorded (Linger.App.client.kept (some ending) false false false).answer
  if let some heard := listed listing then
    return .ok (heard, "")
  let deadline := (← monotonicMs) + Linger.App.client.heldNameMs
  let found ←
    match ← findNamed env name with
    | .ok found =>
      pure found
    | .error refusal =>
      return .error refusal
  match ← found.mapM (unanswered env · (some deadline)) with
  | none =>
    return .ok (.recorded none, "")
  | some (.kept .pane) =>
    match ← env.source.row name with
    | some row =>
      return .ok (.listed row, "")
    | none =>
      return .ok (.recorded none, "")
  | some (.kept kept) =>
    return .ok (.recorded kept.answer, "")
  | some (.held why) =>
    let again ← localRows (reach := reachWord) (only := some [name])
    return .ok (((listed again).map (·, "")).getD (.held, why))

private def cmdListNamed (env : Env) (porcelain : Bool) (names : List String) : IO Reply := do
  let some targets := names.mapM Linger.Target.Remote.parseTarget |
    do
      return { found := ← invalidTarget env }
  let listing ←
    localRows (reach := reachWord) (only :=
        some (targets.filterMap fun t => if t.host.isNone then some t.name else none))
  let mut found : Found := .done
  let mut shown : List (List (String × String)) := []
  for target in targets do
    if let some host := target.host then
      let remote ← remoteRequest env (.list (.named porcelain names)) target.name host
      if let .rows _ rows := remote.shown then
        shown := shown ++ rows
      found := Linger.App.cli.worse found remote.found
    else
      match ← namedHeard env listing target.name with
      | .error refusal =>
        found := Linger.App.cli.worse found refusal
      | .ok (heard, why) =>
        match Linger.App.client.named target.name heard with
        | .lists row =>
          shown := shown ++ [row]
        | .answer .missing =>
          found := Linger.App.cli.worse found (← noSession env target.name)
        | .answer answer =>
          say env s!"no answer for '{target.name}': {why}"
          found := Linger.App.cli.worse found answer
  return { found, shown := .rows porcelain shown }

private def cmdView (env : Env) : View → IO Reply
  | .summary => do
    return { found := .done, shown := .text (← summaryText) }
  | .resurrect => do
    return { found := .done, shown := .text (← env.source.save) }
  | .every porcelain remote => do
    match ← resolveRemotes env remote with
    | some remotes =>
      cmdList env porcelain remotes
    | none =>
      return { found := .refused }
  | .named porcelain names => cmdListNamed env porcelain names

private def afterIn (env : Env) (reply : Reply) : Reply :=
  { reply with
    after :=
      Paths.withDirs env.dirs do
        try
          reply.after
        catch err =>
          say env err.toString }

def perform (env : Env) (request : Request) (deadline : Option Nat := none) : IO Reply :=
  afterIn env <$>
    Paths.withDirs env.dirs do
      try
        match request, Linger.App.cli.plan request with
        | .attach _ target _, .attach mode command =>
          if mode == .readOnly then
            withSession env request target fun s => reply (cmdAttach env s mode command)
          else
            withNew env request target fun s => reply (cmdAttach env s mode command)
        | .list _, .list view =>
          cmdView env view
        | .start target _ _, .start program args =>
          withNew env request target fun s => reply (cmdStart env s (program :: args))
        | .resume target, .resume =>
          withSession env request target fun s => reply (cmdResume env s)
        | .send target (.text _), .deliver bytes =>
          withSession env request target fun s =>
              reply (cmdSend env s (.deliver bytes) (some (ByteArray.mk bytes.toArray)))
        | .send target .stdin, .pipe =>
          withSession env request target fun s => reply (cmdSend env s .pipe env.input)
        | .detach target, .ask m =>
          withSession env request target fun s => reply (requireLive env s m)
        | .kill target, .ask m =>
          withSession env request target fun s => reply (cmdKill env m s)
        | .rename target _, .rename new =>
          withTarget env request target fun name => reply (cmdRename env new name)
        | .capture history target, .ask m =>
          withSession env request target fun s =>
              cmdRead env s m
                (if history then Terminal.Render.history else Terminal.Render.screenText)
        | .resize target _ _, .ask m =>
          withSession env request target fun s => reply (requireLive env s m)
        | .wait targets, .ask m =>
          reply (waitAll env m targets deadline)
        | .serve, .serve =>
          match env.serve with
          | some server =>
            reply server
          | none =>
            say env "serve needs its caller's server, which the command line passes"
            return { found := .refused }
        | .serveTable _ target, .table mode =>
          match env.table with
          | some peer =>
            reply (peer target (mode == .readOnly))
          | none =>
            say env "serve-table needs its caller's peer, which the command line passes"
            return { found := .refused }
        | _, _ =>
          return { found := .unknown }
      catch err =>
        say env err.toString
        return { found := if ← Os.Shell.isNoThread err then Linger.App.cli.noThread else .refused }

def attach (env : Env) (target : String) (readOnly : Bool := false) (command : List String := []) :
    IO Found := (·.found) <$> perform env (.attach readOnly target command)

def list (env : Env) (view : View) : IO Reply := perform env (.list view)

def start (env : Env) (target program : String) (args : List String := []) : IO Found :=
  (·.found) <$> perform env (.start target program args)

def resume (env : Env) (target : String) : IO Found := (·.found) <$> perform env (.resume target)

def send (env : Env) (target : String) (input : Input) : IO Found :=
  (·.found) <$> perform env (.send target input)

def detach (env : Env) (target : String) : IO Found := (·.found) <$> perform env (.detach target)

def kill (env : Env) (target : String) : IO Found := (·.found) <$> perform env (.kill target)

def rename (env : Env) (target new : String) : IO Found :=
  (·.found) <$> perform env (.rename target new)

def capture (env : Env) (target : String) (history : Bool := false) : IO (Found × ByteArray) := do
  let reply ← perform env (.capture history target)
  match reply.shown with
  | .bytes bytes =>
    return (reply.found, bytes)
  | _ =>
    return (reply.found, ByteArray.empty)

def resize (env : Env) (target : String) (cols rows : Nat) : IO Found :=
  (·.found) <$> perform env (.resize target cols rows)

def wait (env : Env) (targets : List String) (deadline : Option Nat := none) : IO Found :=
  (·.found) <$> perform env (.wait targets) deadline

def listening (env : Env) : IO (List Os.Listen.Endpoint) :=
  Paths.withDirs env.dirs do
    let mut pids := [← getpid]
    for listed in ← Paths.listSocketNames do
      let .ok fd ← Client.reach listed.name | continue
      let daemon ←
        try
          peerPid fd
        finally
          close fd
      if let some pid := daemon then
        unless pids.contains pid do
          pids := pids ++ [pid]
    let mut endpoints := []
    for pid in pids do
      for endpoint in ← Os.Shell.listening pid do
        unless endpoints.contains endpoint do
          endpoints := endpoints ++ [endpoint]
    return endpoints

end Linger.App.Api
