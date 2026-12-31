module

public import Os.WorldCode
import Os.CoreCode.Tail
import Os.CoreCode.Write
public import Std.Sync.Mutex

public section

namespace Os.Shell.Command

private def tryWaitOf (what : String) (pid : UInt32)
    (ended : Std.Mutex (Option (Except IO.Error UInt32))) : IO (Option UInt32) := do
  let found ←
    ended.atomically do
        if let some ended← get then
          return some ended
        let ended : Option (Except IO.Error UInt32) ←
          match ← Os.Shell.reapNohang pid with
          | .running =>
            pure none
          | .exited code =>
            pure (some (.ok code.toUInt32))
          | .signaled signal =>
            pure (some (.ok (128 + signal.toUInt32)))
          | .unreapable =>
            pure (some (.error (IO.userError s!"{what}: process {pid} cannot be reaped")))
        set ended
        return ended
  match found with
  | none =>
    return none
  | some ended =>
    return some (← IO.ofExcept ended)

private def waitOf (what : String) (tryWait : IO (Option UInt32)) : IO UInt32 := do
  let mut step := 1
  repeat
    if let some status← tryWait then
      return status
    Os.Shell.pause step
    step := min 50 (2 * step)
  throw (IO.userError s!"{what}: its wait ended without its command's end")

private def signalOf (pid signal : UInt32) (group : Bool)
    (ended : Std.Mutex (Option (Except IO.Error UInt32))) : IO Unit := do
  ended.atomically do
      if (← get).isNone then
        if group then
          try
            discard <| Os.Shell.signalGroup pid signal
          catch _ =>
            pure ()
        try
          Os.Shell.kill pid signal
        catch _ =>
          pure ()

private def killStarted (pid : UInt32) (isolated : Bool) : IO Unit := do
  if isolated then
    discard <| (Os.Shell.signalGroup pid 9).toBaseIO
  discard <| (Os.Shell.kill pid 9).toBaseIO
  let deadline := (← Os.Shell.monotonicMs) + Os.hangMs
  repeat
    match ← (Os.Shell.reapNohang pid).toBaseIO with
    | .ok .running =>
      unless ← Os.Shell.nap deadline 10 do
        break
    | _ =>
      break

structure End.State where
  fd : Option UInt32
  users : Nat := 0
  closing : Bool := false
  last : Bool := false

structure End where
  state : IO.Ref End.State

def End.of (fd : UInt32) : BaseIO End := do
  return { state := ← IO.mkRef { fd := some fd } }

def End.use {α : Type} (e : End) (act : UInt32 → IO α) : IO (Option α) := do
  let taken ←
    e.state.modifyGet fun s =>
        match s.fd, s.closing with
        | some fd, false => (some fd, { s with users := s.users + 1 })
        | _, _ => (none, s)
  let some fd := taken | return none
  try
    return some (← act fd)
  finally
    let last ←
      e.state.modifyGet fun s =>
          if s.closing && s.users == 1 then
            (s.fd,
              { s with
                fd := none, users := 0 })
          else (none, { s with users := s.users - 1 })
    if let some fd := last then
      Os.Shell.close fd

def End.close (e : End) : IO Unit := do
  let now ←
    e.state.modifyGet fun s =>
        if s.users == 0 then
          (s.fd,
            { s with
              fd := none, closing := true })
        else (none, { s with closing := true })
  if let some fd := now then
    Os.Shell.close fd

private def End.next (e : End) : IO (Option ByteArray) := do
  let got ←
    try
      e.use (Os.Shell.read · 65536)
    catch _ =>
      pure (some none)
  match got with
  | some (some bytes) =>
    if bytes.isEmpty then
      e.close
      return none
    return some bytes
  | some none =>
    e.close
    return none
  | none =>
    return none

def sliceMs : Nat := 200

def End.last (e : End) : BaseIO Unit := e.state.modify ({ · with last := true })

def End.closing (e : End) : BaseIO Bool := do
  let s ← e.state.get
  return s.closing || s.fd.isNone

inductive Got where
  | bytes (bytes : ByteArray)
  | ended
  | late

def End.nextBy (e : End) (deadline : Option Nat) : IO Got := do
  repeat
    if ← e.closing then
      return .ended
    let last := (← e.state.get).last
    let now ← Os.Shell.monotonicMs
    let slice ←
      match deadline with
      | some due =>
        if due ≤ now then
          return .late
        pure (min sliceMs (due - now))
      | none =>
        pure sliceMs
    let ready ←
      try
        e.use fun fd => do
            let revents ←
              Os.Shell.poll #[fd] #[Os.Shell.POLLIN] (if last then 0 else Int32.ofNat slice)
            return (revents[0]?.getD 0) != 0
      catch _ =>
        pure (some true)
    match ready with
    | none =>
      return .ended
    | some false =>
      if last then
        e.close
        return .ended
    | some true =>
      match ← e.next with
      | some bytes =>
        return .bytes bytes
      | none =>
        return .ended
  return .ended

def Talk.errorsCap : Nat := 64 * 1024

private def drainTail (e : End) : IO ByteArray := do
  let mut tail : Os.Tail := {}
  repeat
    let .bytes bytes ← e.nextBy none | break
    tail := tail.add Talk.errorsCap bytes
  return tail.lines Talk.errorsCap

structure Talk where
  pid : UInt32
  input : End
  output : End
  stderr : Task (Except IO.Error ByteArray)
  errorEnd : End
  isolated : Bool
  ended : Std.Mutex (Option (Except IO.Error UInt32))

def talk (executable : String) (args : Array String) (isolated : Bool) :
    IO (Except Os.Shell.SpawnFailure Talk) := do
  unless ← Os.Shell.threadRoom do
    throw (← Os.Shell.noThread executable)
  match ← Os.Shell.trySpawnPiped executable args isolated with
  | .error failure =>
    return .error failure
  | .ok piped =>
    Os.Shell.setNonblock piped.input
    let errors ← End.of piped.errors
    let stderr ←
      try
        Os.Shell.dedicated executable (drainTail errors)
      catch failure =>
        killStarted piped.pid isolated
        errors.close
        Os.Shell.close piped.input
        Os.Shell.close piped.output
        throw failure
    return .ok
        { pid := piped.pid, input := ← End.of piped.input, output := ← End.of piped.output, stderr,
          errorEnd := errors, isolated, ended := ← Std.Mutex.new none }

private def Talk.write (t : Talk) (bytes : ByteArray) : IO Bool := do
  try
    return (← t.input.use (Os.Shell.writeAll · bytes)).isSome
  catch _ =>
    return false

inductive Wrote where
  | whole
  | broken (count : Nat)
  | late (count : Nat)

def Wrote.count (size : Nat) : Wrote → Nat
  | .whole => size
  | .broken count | .late count => count

def Talk.writeBy (t : Talk) (bytes : ByteArray) (deadline : Option Nat) : IO Wrote := do
  let mut off := 0
  repeat
    if ← t.input.closing then
      return .broken off
    let attempt ←
      try
        t.input.use (Os.Shell.write · bytes (USize.ofNat off))
      catch _ =>
        pure none
    let some result := attempt | return .broken off
    match Os.Write.next bytes.size off result with
    | .done =>
      return .whole
    | .write to =>
      off := to
    | .gone =>
      return .broken off
    | .await =>
      let now ← Os.Shell.monotonicMs
      let slice ←
        match deadline with
        | some due =>
          if due ≤ now then
            return .late off
          pure (min sliceMs (due - now))
        | none =>
          pure sliceMs
      try
        discard <| t.input.use fun fd => Os.Shell.poll #[fd] #[Os.Shell.POLLOUT] (Int32.ofNat slice)
      catch _ =>
        return .broken off
  return .broken off

def Talk.hangUp (t : Talk) : IO Unit := t.input.close

def Talk.read (t : Talk) : IO (Option ByteArray) := t.output.next

def Talk.readBy (t : Talk) (deadline : Option Nat) : IO Got := t.output.nextBy deadline

def Talk.errors (t : Talk) : IO String := do
  return ((← IO.wait t.stderr).toOption.bind String.fromUTF8?).getD ""

def Talk.errorsBy (t : Talk) (deadline : Nat) : IO String := do
  t.errorEnd.last
  while !(← IO.hasFinished t.stderr) do
    unless ← Os.Shell.nap deadline 10 do
      t.errorEnd.close
      break
  t.errors

def Talk.tryWait (t : Talk) : IO (Option UInt32) := tryWaitOf "talk" t.pid t.ended

def Talk.wait (t : Talk) : IO UInt32 := waitOf "talk" t.tryWait

def Talk.finish (t : Talk) : IO UInt32 := do
  t.hangUp
  t.wait

private def Talk.kill (t : Talk) : IO Unit := signalOf t.pid 9 t.isolated t.ended

def Talk.waitBy (t : Talk) (deadline : Nat) : IO (Option UInt32) := do
  let mut step := 1
  repeat
    if let some status← t.tryWait then
      return some status
    unless ← Os.Shell.nap deadline step do
      return ← t.tryWait
    step := min 50 (2 * step)
  return none

def reapMs : Nat := 1000

def Talk.stop (t : Talk) : IO Unit := do
  t.hangUp
  t.kill
  discard <| (t.waitBy ((← Os.Shell.monotonicMs) + reapMs)).toBaseIO
  t.output.close

def Talk.finishBy (t : Talk) (deadline : Nat) : IO UInt32 := do
  t.hangUp
  if let some status← t.waitBy deadline then
    return status
  t.stop
  return (← t.tryWait).getD (128 + 9)

private def Talk.signal (t : Talk) (signal : UInt32) : IO Unit :=
  signalOf t.pid signal false t.ended

def Talk.endBy (t : Talk) (graceMs : Nat) : IO Unit := do
  t.hangUp
  unless t.isolated do
    t.signal 15
    discard <| t.waitBy ((← Os.Shell.monotonicMs) + graceMs)
  t.stop

private def Talk.over (t : Talk) : IO Bool :=
  t.ended.atomically do
    if (← get).isSome then
      return true
    return (← Os.Shell.peekNohang t.pid) != .running

structure Job (α : Type) where
  talk : Talk
  stdout : Task (Except IO.Error α)

def text (limit : Option Nat) (t : Talk) : IO String := do
  let mut bytes := ByteArray.empty
  let mut exceeded := false
  repeat
    let .bytes chunk ← t.readBy none | break
    if !exceeded && limit.all (bytes.size + chunk.size ≤ ·) then
      bytes := bytes ++ chunk
    else
      exceeded := true
  if exceeded then
    throw (IO.userError s!"command output exceeds {limit.getD 0} bytes")
  let some text := String.fromUTF8? bytes
    | throw (IO.userError "command output is not UTF-8")
  return text

def tryStart {α : Type} (executable : String) (args : Array String) (read : Talk → IO α)
    (input : ByteArray := .empty) : IO (Except Os.Shell.SpawnFailure (Job α)) := do
  match ← talk executable args (isolated := true) with
  | .error failure =>
    return .error failure
  | .ok t =>
    let stdout ←
      try
        Os.Shell.dedicated executable (read t)
      catch failure =>
        t.stop
        throw failure
    discard <| t.write input
    t.hangUp
    return .ok { talk := t, stdout }

def start {α : Type} (executable : String) (args : Array String) (read : Talk → IO α)
    (input : ByteArray := .empty) : IO (Job α) := do
  match ← tryStart executable args read input with
  | .ok job =>
    return job
  | .error failure =>
    throw (IO.userError s!"could not execute '{executable}': {failure.why}")

structure Fed (α : Type) where
  exitCode : UInt32
  stdout : α
  stderr : String

def poll {α : Type} (pending : IO.Ref (Option (Job α))) : IO (Option (Fed α)) := do
  if let some job← pending.get then
    if (← IO.hasFinished job.stdout) && (← job.talk.over) then
      job.talk.errorEnd.last
      if ← IO.hasFinished job.talk.stderr then
        if let some exitCode← job.talk.tryWait then
          pending.set none
          let stdout ← IO.ofExcept (← IO.wait job.stdout)
          return some { exitCode, stdout, stderr := ← job.talk.errors }
  return none

private def Job.readBy {α : Type} (job : Job α) (deadline : Nat) : IO Unit := do
  while !((← IO.hasFinished job.stdout) && (← IO.hasFinished job.talk.stderr)) do
    unless ← Os.Shell.nap deadline 5 do
      break

private def Job.retire {α : Type} (job : Job α) : IO Unit := do
  job.talk.output.close
  job.talk.errorEnd.close
  discard <| IO.wait job.stdout
  discard <| IO.wait job.talk.stderr

def finish {α : Type} (pending : IO.Ref (Option (Job α))) : IO (Option (Fed α)) := do
  let some job ← pending.get | return none
  pending.set none
  job.talk.kill
  let ended ← (job.talk.waitBy ((← Os.Shell.monotonicMs) + reapMs)).toBaseIO
  job.talk.output.last
  job.talk.errorEnd.last
  job.readBy ((← Os.Shell.monotonicMs) + Os.hangMs)
  job.retire
  let some exitCode ← IO.ofExcept ended | return none
  if exitCode == 128 + 9 then
    return none
  let stdout ← IO.ofExcept (← IO.wait job.stdout)
  return some { exitCode, stdout, stderr := ← job.talk.errors }

def stop {α : Type} (pending : IO.Ref (Option (Job α))) (graceMs : Nat := 0) : IO Unit := do
  if let some job← pending.get then
    pending.set none
    if graceMs > 0 then
      job.talk.signal 15
      job.readBy ((← Os.Shell.monotonicMs) + graceMs)
    job.talk.stop
    job.retire

end Os.Shell.Command
