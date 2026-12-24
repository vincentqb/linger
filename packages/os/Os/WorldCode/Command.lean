module

public import Os.WorldCode
import Os.CoreCode.Tail
import Os.CoreCode.Write
public import Std.Sync.Mutex

public section

/-! A cancellable command with one owner. Both pipe readers and the isolated
process group live until that owner collects or stops the job. A transport, which runs a host's
`serve`, is a talk instead (`Talk`), on raw pipes. Both run on pipes whose ends this process keeps
(`Os.Shell.trySpawnPiped`), and this process reaps each command itself, never through Lean's
runtime, which reaps a program it starts in the background, letting its id go, and which on Linux,
while a program it started runs, takes SIGCHLD from the handler of a signal pipe
(`Os.Shell.signalPipe`) and then leaves it at its default action. -/

namespace Os.Shell.Command

/-- The exit status of the command `pid` once it has ended, 128 + N when signal N ended it, without
waiting, as `ended` holds it under its lock: reaped now when it has ended and is not yet, none while
it runs. A command that cannot be reaped, as one that is not this process's child, throws, saying so
of `what`, and is never signalled again (`signalOf`). -/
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

/-- Wait for a command to end, with no deadline, as a wait for a child does: its exit status, as
`tryWait` gives it, looked at again after a pause that doubles from 1 ms to 50 ms. -/
private def waitOf (what : String) (tryWait : IO (Option UInt32)) : IO UInt32 := do
  let mut step := 1
  repeat
    if let some status← tryWait then
      return status
    Os.Shell.pause step
    step := min 50 (2 * step)
  throw (IO.userError s!"{what}: its wait ended without its command's end")

/-- Send the command `pid` signal `signal`, and first its group when it leads one, `group`, unless
it was reaped, as `ended` holds it under its lock, and signal nothing after its reap: a signal and
a reap of it never interleave (`tryWaitOf`). Darwin's `killpg` refuses a group whose only member
is its ended, unreaped leader (EPERM), and a group with no process left has nothing to signal, so
the leader is signalled itself too. -/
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

/-- Kill the command `pid` that `reading` or `talk` just started, which no job or talk holds yet,
with signal 9, and its group when it leads one, `isolated`, and reap it, looking every 10 ms until
`Os.hangMs` passes (`Os.Shell.nap`): a command whose output or errors no thread can read ends at
once. -/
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

/-- A started command and its two pipe readers, held by one owner until it collects the
job with `poll` or retires it with `stop`. -/
structure Job where
  /-- The process's id, the leader of its own session and process group, whose id it keeps until
  it is reaped. -/
  pid : UInt32
  /-- Its standard output, read to the end on a dedicated task. -/
  stdout : Task (Except IO.Error String)
  /-- Its standard error, read to the end on a dedicated task. -/
  stderr : Task (Except IO.Error String)
  /-- How it ended, once reaped: its exit status, 128 + N when signal N ended it, or why it could
  not be reaped (`tryWaitOf`). -/
  ended : Std.Mutex (Option (Except IO.Error UInt32))

/-- What `read` reads of the pipe end `fd`, which is then closed, whatever `read` did. -/
private def closing (fd : UInt32) (read : UInt32 → IO String) : IO String := do
  try
    read fd
  finally
    Os.Shell.close fd

/-- Spawn `executable` with `args` in a new session and process group, on pipes whose ends this
process keeps (`Os.Shell.trySpawnPiped`), its standard input ended at once and each output read
with `out` and `err` on a thread of its own (`Os.Shell.dedicated`), which closes it once read, once
this process found that one can start: the job, or why the program could not start, and otherwise
a throw that starts nothing. When a reader cannot start, the process is killed and reaped first
(`killStarted`). -/
private def reading (executable : String) (args : Array String) (out err : UInt32 → IO String) :
    IO (Except Os.Shell.SpawnFailure Job) := do
  unless ← Os.Shell.threadRoom do
    throw (← Os.Shell.noThread executable)
  match ← Os.Shell.trySpawnPiped executable args true with
  | .error failure =>
    return .error failure
  | .ok piped =>
    -- its input ends at once, as `/dev/null` gives it none
    Os.Shell.close piped.input
    let stdout ←
      try
        Os.Shell.dedicated executable (closing piped.output out)
      catch failure =>
        killStarted piped.pid true
        Os.Shell.close piped.output
        Os.Shell.close piped.errors
        throw failure
    let stderr ←
      try
        Os.Shell.dedicated executable (closing piped.errors err)
      catch failure =>
        killStarted piped.pid true
        Os.Shell.close piped.errors
        throw failure
    return .ok { pid := piped.pid, stdout, stderr, ended := ← Std.Mutex.new none }

/-- Drain the whole pipe while retaining at most `limit` bytes, when given. After overflow,
keep draining so the child cannot block on a full pipe; refuse the result at EOF. A read that would
block, which only a descriptor that does not block gives, ends it. -/
private def readLimited (fd : UInt32) (limit : Option Nat) : IO String := do
  let mut bytes := ByteArray.empty
  let mut exceeded := false
  repeat
    let some chunk ← Os.Shell.read fd 65536 | break
    if chunk.isEmpty then
      break
    match limit with
    | some cap =>
      if !exceeded && bytes.size + chunk.size ≤ cap then
        bytes := bytes ++ chunk
      else
        exceeded := true
    | none =>
      bytes := bytes ++ chunk
  if let some cap := limit then
    if exceeded then
      throw (IO.userError s!"command output exceeds {cap} bytes")
  let some text := String.fromUTF8? bytes
    | throw (IO.userError "command output is not UTF-8")
  return text

/-- Spawn `executable` with `args` in a new session and process group, with its standard input
ended and both outputs piped, and start draining each pipe on its own thread (`reading`): the job,
or why the program could not start, as one not found (`Os.Shell.SpawnFailure.notFound`). -/
def tryStart (executable : String) (args : Array String) : IO (Except Os.Shell.SpawnFailure Job) :=
  reading executable args (readLimited · none) (readLimited · none)

/-- `reading`, and a throw, in the operating system's words, when the program cannot start. -/
private def started (executable : String) (args : Array String) (out err : UInt32 → IO String) :
    IO Job := do
  match ← reading executable args out err with
  | .ok job =>
    return job
  | .error failure =>
    throw (IO.userError s!"could not execute '{executable}': {failure.why}")

/-- Spawn `executable` with `args` in a new session and process group, with its standard input
ended and both outputs piped, and start draining each pipe on its own thread (`reading`). A program
that cannot start throws, in the operating system's words. -/
def start (executable : String) (args : Array String) : IO Job :=
  started executable args (readLimited · none) (readLimited · none)

/-- A cancellable command with bounded retained output. Standard error retains at
most 64 KiB; readers still drain both pipes after overflow until collection or cancellation. -/
def startLimited (executable : String) (args : Array String) (limit : Nat) : IO Job :=
  started executable args (readLimited · (some limit)) (readLimited · (some (64 * 1024)))

/-- The job's exit status once it has ended, 128 + N when signal N ended it, without waiting:
reaped now when it has ended and is not yet, none while it runs (`tryWaitOf`). -/
private def Job.tryWait (job : Job) : IO (Option UInt32) := tryWaitOf "command" job.pid job.ended

/-- Wait for the job's leader to end, with no deadline (`waitOf`): its exit status. -/
private def Job.wait (job : Job) : IO UInt32 := waitOf "command" job.tryWait

/-- Collect only a completed child with closed pipes. Clear ownership immediately
after reaping, before a pipe error can throw: cleanup must never signal a reused PID. -/
def poll (pending : IO.Ref (Option Job)) : IO (Option IO.Process.Output) := do
  if let some job← pending.get then
    if (← IO.hasFinished job.stdout) && (← IO.hasFinished job.stderr) then
      if let some exitCode← job.tryWait then
        pending.set none
        let stdout ← IO.ofExcept (← IO.wait job.stdout)
        let stderr ← IO.ofExcept (← IO.wait job.stderr)
        return some { exitCode, stdout, stderr }
  return none

/-- Force-retire the job's process group, whose id the unreaped leader keeps, and the leader, with
signal 9, unless the leader was reaped (`signalOf`): a group with no process left, or whose only
member is its ended, unreaped leader, as Darwin's `killpg` refuses it, has nothing to retire. -/
private def retireGroup (job : Job) : IO Unit := signalOf job.pid 9 true job.ended

/-- Retire the job as `stop` does, with no grace, and give what it wrote when its leader had ended
by itself before the retirement: its exit status and both outputs, read to their end once its
group is retired, so that no reader still owes what came before. A leader the retirement killed
ends by signal 9, its status 128 + 9 as a shell reports it, and gives none, nor does a job already
collected or stopped. -/
def finish (pending : IO.Ref (Option Job)) : IO (Option IO.Process.Output) := do
  let some job ← pending.get | return none
  pending.set none
  let waited ← IO.mkRef (none : Option UInt32)
  try
    try
      retireGroup job
    finally
      waited.set (some (← job.wait))
  finally
    discard <| IO.wait job.stdout
    discard <| IO.wait job.stderr
  let some exitCode ← waited.get | return none
  if exitCode == 128 + 9 then
    return none
  let stdout ← IO.ofExcept (← IO.wait job.stdout)
  let stderr ← IO.ofExcept (← IO.wait job.stderr)
  return some { exitCode, stdout, stderr }

/-- Optionally give the leader time to retire separately isolated children.
Then retire its group before reaping the leader, whose reserved PID identifies
the group even when a descendant still holds a pipe. Join both readers on every
path. The force is SIGKILL; the cooperative request, SIGTERM to the leader, as each signal of the
job, reaches it only while it is unreaped (`signalOf`). -/
def stop (pending : IO.Ref (Option Job)) (graceMs : Nat := 0) : IO Unit := do
  if let some job← pending.get then
    pending.set none
    try
      try
        try
          if graceMs > 0 then
            signalOf job.pid 15 false job.ended
            let deadline := (← Os.Shell.monotonicMs) + graceMs
            repeat
              if (← IO.hasFinished job.stdout) && (← IO.hasFinished job.stderr) then
                break
              unless ← Os.Shell.nap deadline 5 do
                break
        finally
          retireGroup job
      finally
        discard job.wait
    finally
      discard <| IO.wait job.stdout
      discard <| IO.wait job.stderr

/-! ## Talks: a host's `serve` through its transport

A transport runs on pipes whose ends this process keeps as raw descriptors
(`Os.Shell.trySpawnPiped`), so that its owner reads what it writes as it comes, a read at most
64 KiB that waits only while nothing has come (`Talk.read`), and holds of it only what the owner
keeps. -/

/-- The state of one end of a pipe this process keeps (`End`): its descriptor until it closes, how
many users are reading or writing it now, and whether a close waits for them. -/
structure End.State where
  /-- The descriptor, until the end closes. -/
  fd : Option UInt32
  /-- How many users are reading or writing it now. -/
  users : Nat := 0
  /-- Whether a close was asked, which the last of them makes. -/
  closing : Bool := false

/-- One end of a pipe this process keeps, which closes only once none of its users is reading or
writing it: a close asked while one is waits for the last of them, as a handle Lean's runtime
closes once nothing refers to it, so that no read or write reaches its descriptor once it closed,
nor with it one the system gave another file meanwhile. -/
structure End where
  /-- Its descriptor, its users and its close. -/
  state : IO.Ref End.State

/-- An open end of a pipe, on `fd`. -/
def End.of (fd : UInt32) : BaseIO End := do
  return { state := ← IO.mkRef { fd := some fd } }

/-- Run `act` on the end's descriptor as one of its users: what it gave, or `none` once the end is
closed or a close was asked. When a close was asked meanwhile, the last of its users closes it. -/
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

/-- Close the end: now when none of its users is reading or writing it, else once the last of them
is done; a closed end stays closed. -/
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

/-- The next bytes of a read end, as they come, at most 64 KiB, as `Os.Shell.read` reads them:
none once it ends or cannot be read, after which it is closed, and once it is closed. Its
descriptor blocks, so a read waits until bytes come or the stream ends: a read that would block,
which only a descriptor that does not block gives, is one that cannot be read. -/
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

/-- How long one wait of a talk's read or write lasts before it looks again at its deadline and at
whether a close was asked of its end: a fifth of a second, so that an end closed meanwhile or a
deadline passed ends the wait within it. -/
def sliceMs : Nat := 200

/-- Whether a close of the end was asked, or it is closed: no read or write takes it any more. -/
def End.closing (e : End) : BaseIO Bool := do
  let s ← e.state.get
  return s.closing || s.fd.isNone

/-- What a read of an end that waits until a deadline got (`End.nextBy`). -/
inductive Got where
  /-- The next bytes, as they came, at most 64 KiB. -/
  | bytes (bytes : ByteArray)
  /-- The end of the stream, a read that failed, or a close asked of the end. -/
  | ended
  /-- Nothing, before the deadline passed. -/
  | late

/-- The next bytes of a read end, as `End.next` reads them, waiting for them until `deadline`, when
given: the end is polled a slice at a time (`sliceMs`), and after each slice the deadline and the
end's close are looked at again, so that a read stops within a slice of the deadline, `late`, or of
a close asked of the end, `ended`, though its writer never writes or ends. A poll that says the end
can be read leaves a read that does not wait. -/
def End.nextBy (e : End) (deadline : Option Nat) : IO Got := do
  repeat
    if ← e.closing then
      return .ended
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
            let revents ← Os.Shell.poll #[fd] #[Os.Shell.POLLIN] (Int32.ofNat slice)
            return (revents[0]?.getD 0) != 0
      catch _ =>
        pure (some true)
    match ready with
    | none =>
      return .ended
    | some false =>
      continue
    | some true =>
      match ← e.next with
      | some bytes =>
        return .bytes bytes
      | none =>
        return .ended
  return .ended

/-- How much of the end of a command's standard error a talk keeps: its last 64 KiB. -/
def Talk.errorsCap : Nat := 64 * 1024

/-- Read `e` to its end as it comes, so that its writer never waits on a full pipe, keeping its end
(`Os.Tail`): its last lines, at most `Talk.errorsCap` bytes, until it ends or a close is asked of
it (`End.nextBy`). A transport tells why it failed last, after whatever it wrote first, so the end
of what it wrote is what tells it. -/
private def drainTail (e : End) : IO ByteArray := do
  let mut tail : Os.Tail := {}
  repeat
    let .bytes bytes ← e.nextBy none | break
    tail := tail.add Talk.errorsCap bytes
  return tail.lines Talk.errorsCap

/-- A command its owner converses with, on pipes whose ends this process keeps (`End`): its
standard input, which the owner writes while it holds it open (`Talk.writeBy`), its standard output,
which the owner reads as it comes (`Talk.read`), and its standard error, which a dedicated task
reads to its end as it comes, keeping its last lines (`Talk.errors`). Every signal and reap of the
process looks first at how it ended (`ended`), so that none reaches its id once it was reaped,
which the system may give another process. -/
structure Talk where
  /-- The process's id, the leader of a session and process group of its own when isolated. -/
  pid : UInt32
  /-- The write end of its standard input. -/
  input : End
  /-- The read end of its standard output. -/
  output : End
  /-- The last lines of its standard error, read to the end on a dedicated task. -/
  stderr : Task (Except IO.Error ByteArray)
  /-- The read end of its standard error, which that task reads, and which a close asked of it
  ends (`Talk.errorsBy`). -/
  errorEnd : End
  /-- Whether it leads a session and process group of its own. -/
  isolated : Bool
  /-- How it ended, once reaped: its exit status, 128 + N when signal N ended it, or why it could
  not be reaped. -/
  ended : Std.Mutex (Option (Except IO.Error UInt32))

/-- Start `executable` with `args`, its standard input and output on pipes its owner holds and its
standard error read to the end on a dedicated task, of which its last lines are kept: the talk, or
why the program could not start (`Os.Shell.trySpawnPiped`); and a throw when no thread can start to
read its errors (`Os.Shell.dedicated`), before the command starts, or once it is killed and reaped
when the thread could start before it and not after (`killStarted`). Its standard input's end here
does not block, which no other program sees, as it shares none of this process's ends. An
`isolated` command leads a new session and process group, so that it reaches no terminal; any other
shares this process's group and terminal, as a transport asking its user for a password does.
Either starts with every signal at its default action, none blocked and no descriptor open but its
standard three. -/
def talk (executable : String) (args : Array String) (isolated : Bool) :
    IO (Except Os.Shell.SpawnFailure Talk) := do
  unless ← Os.Shell.threadRoom do
    throw (← Os.Shell.noThread executable)
  match ← Os.Shell.trySpawnPiped executable args isolated with
  | .error failure =>
    return .error failure
  | .ok piped =>
    -- this process's own end, which no other program shares: a write that would wait returns
    -- (`Talk.writeBy`)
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

/-- Write `bytes` whole to the command's standard input: whether all of it was written, which it is
not once the input is closed or the command no longer reads it. -/
private def Talk.write (t : Talk) (bytes : ByteArray) : IO Bool := do
  try
    return (← t.input.use (Os.Shell.writeAll · bytes)).isSome
  catch _ =>
    return false

/-- What a write of a talk's input that waits until a deadline came to (`Talk.writeBy`). -/
inductive Wrote where
  /-- Every byte was written. -/
  | whole
  /-- The input closed, or the command no longer reads it, after this many bytes. -/
  | broken (count : Nat)
  /-- The deadline passed after this many bytes, the command taking no more. -/
  | late (count : Nat)

/-- How many bytes a write wrote before it ended (`Talk.writeBy`): all of `size` when whole. -/
def Wrote.count (size : Nat) : Wrote → Nat
  | .whole => size
  | .broken count | .late count => count

/-- Write `bytes` whole to the command's standard input, attempt after attempt, each from where the
last one stopped, as `Os.Write.next` decides, until `deadline`, when given: an input that takes
nothing is polled a slice at a time (`sliceMs`), and after each slice the deadline and the input's
close are looked at again, so that a write stops within a slice of the deadline, `late`, or of a
close asked of the input, `broken`, though the command never reads it, each with how many bytes it
wrote. Its end does not block (`talk`), so no attempt waits. -/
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

/-- Close the command's standard input, so that it reads its end, once no write is under way. -/
def Talk.hangUp (t : Talk) : IO Unit := t.input.close

/-- The next bytes the command writes to its standard output, as they come, at most 64 KiB: none
once its output ends or cannot be read, after which the output is closed. -/
def Talk.read (t : Talk) : IO (Option ByteArray) := t.output.next

/-- The next bytes the command writes to its standard output, as `Talk.read` reads them, waiting
for them until `deadline`, when given, and ending within a slice of a close of the output
(`End.nextBy`). -/
def Talk.readBy (t : Talk) (deadline : Option Nat) : IO Got := t.output.nextBy deadline

/-- The last lines the command wrote to its standard error, once it has ended it, at most
`Talk.errorsCap` bytes: empty when they are not text. -/
def Talk.errors (t : Talk) : IO String := do
  return ((← IO.wait t.stderr).toOption.bind String.fromUTF8?).getD ""

/-- The last lines the command wrote to its standard error, as `Talk.errors` gives them, once it
ended it or `deadline` passed: past it, its reading is closed (`End.nextBy`), so that a descendant
that holds it open and writes nothing, as one the command left running does, holds no caller,
which gets what was read by then. -/
def Talk.errorsBy (t : Talk) (deadline : Nat) : IO String := do
  while !(← IO.hasFinished t.stderr) do
    unless ← Os.Shell.nap deadline 10 do
      t.errorEnd.close
      break
  t.errors

/-- The command's exit status once it has ended, 128 + N when signal N ended it, without waiting:
reaped now when it has ended and is not yet, none while it runs. A command that cannot be reaped,
as one that is not this process's child, throws, and is never signalled again. -/
def Talk.tryWait (t : Talk) : IO (Option UInt32) := tryWaitOf "talk" t.pid t.ended

/-- Wait for the command to end, with no deadline, as a wait for a child does: its exit status,
looked at again after a pause that doubles from 1 ms to 50 ms. -/
def Talk.wait (t : Talk) : IO UInt32 := waitOf "talk" t.tryWait

/-- Close the command's standard input and wait for it to end: its exit status. -/
def Talk.finish (t : Talk) : IO UInt32 := do
  t.hangUp
  t.wait

/-- Kill the command now with signal 9, and its group when it leads one, unless it was reaped, and
signal nothing after its reap: a signal and a reap of it never interleave (`Talk.ended`). -/
private def Talk.kill (t : Talk) : IO Unit := signalOf t.pid 9 t.isolated t.ended

/-- End the command now: close its standard input, kill it, and its group when it leads one, reap
it, and close its standard output once no read is under way, as a read that has not reached its
end leaves it. Its standard error is read to its end still, for `Talk.errors`. -/
def Talk.stop (t : Talk) : IO Unit := do
  t.hangUp
  t.kill
  try
    discard t.wait
  catch _ =>
    pure ()
  t.output.close

/-- The command's exit status once it has ended, looked at until `deadline` as `Talk.wait` looks,
each pause cut short at the deadline (`Os.Shell.nap`): none when it still runs then. -/
def Talk.waitBy (t : Talk) (deadline : Nat) : IO (Option UInt32) := do
  let mut step := 1
  repeat
    if let some status← t.tryWait then
      return some status
    unless ← Os.Shell.nap deadline step do
      return ← t.tryWait
    step := min 50 (2 * step)
  return none

/-- Close the command's standard input and wait for it to end until `deadline`: its exit status, or,
when it still runs then, the status `Talk.stop` leaves once it ended it, 128 + 9. -/
def Talk.finishBy (t : Talk) (deadline : Nat) : IO UInt32 := do
  t.hangUp
  if let some status← t.waitBy deadline then
    return status
  t.stop
  return (← t.tryWait).getD (128 + 9)

/-- Send the command signal `signal` unless it was reaped, and signal nothing after its reap
(`Talk.ended`), as `Talk.kill` does. -/
private def Talk.signal (t : Talk) (signal : UInt32) : IO Unit :=
  signalOf t.pid signal false t.ended

/-- End the command, its owner having given it up: as `Talk.stop` does, at once for one that leads a
group of its own, whose whole group it kills; and for one that shares this process's terminal,
after SIGTERM first and up to `graceMs` for it to end, since a program that changed the terminal,
as ssh asking for a password turns its echo off, puts it back as SIGTERM ends it, which SIGKILL
leaves it no time to do. -/
def Talk.endBy (t : Talk) (graceMs : Nat) : IO Unit := do
  t.hangUp
  unless t.isolated do
    t.signal 15
    discard <| t.waitBy ((← Os.Shell.monotonicMs) + graceMs)
  t.stop

/-- A command given its input whole, whose standard output a dedicated task reads, held by one
owner until it collects the command with `Feeding.poll` or `Feeding.finish` or retires it with
`Feeding.stop`. -/
structure Feeding (α : Type) where
  /-- The command, the leader of a session and process group of its own. -/
  talk : Talk
  /-- What its owner read of its standard output, read to the end on a dedicated task. -/
  stdout : Task (Except IO.Error α)

/-- Start `executable` with `args` in a new session and process group, as `talk` starts an isolated
command, its standard output read on a dedicated task as `consume` reads it, through `Talk.read`,
and `input` its standard input: written whole once its output is being read, then closed, so that
the command reads it and then its end, and a command that ends without reading it loses what it
did not take. For an input a pipe holds at once, as a few lines of requests are: a longer one
waits for the command to read it. A program that cannot start throws, in the operating system's
words. -/
def startFeeding {α : Type} (executable : String) (args : Array String) (input : ByteArray)
    (consume : Talk → IO α) : IO (Feeding α) := do
  match ← talk executable args (isolated := true) with
  | .error failure =>
    throw (IO.userError s!"could not execute '{executable}': {failure.why}")
  | .ok t =>
    let stdout ←
      try
        Os.Shell.dedicated executable (consume t)
      catch failure =>
        t.stop
        throw failure
    discard <| t.write input
    t.hangUp
    return { talk := t, stdout }

/-- What a fed command gave: its exit status, then what its owner read of its standard output, and
the last lines of its standard error (`Talk.errors`). -/
structure Fed (α : Type) where
  /-- Its exit status, 128 + N when signal N ended it. -/
  exitCode : UInt32
  /-- What its owner read of its standard output. -/
  stdout : α
  /-- The last lines of its standard error. -/
  stderr : String

/-- Collect only a command that has ended with both its outputs read to their end, as `poll`
collects a job. Clear ownership immediately after reaping, before a reader's error can throw:
cleanup must never signal a reused PID. -/
def Feeding.poll {α : Type} (pending : IO.Ref (Option (Feeding α))) : IO (Option (Fed α)) := do
  if let some job← pending.get then
    if (← IO.hasFinished job.stdout) && (← IO.hasFinished job.talk.stderr) then
      if let some exitCode← job.talk.tryWait then
        pending.set none
        let stdout ← IO.ofExcept (← IO.wait job.stdout)
        return some { exitCode, stdout, stderr := ← job.talk.errors }
  return none

/-- Retire the command as `Feeding.stop` does, and give what it wrote when its leader had ended by
itself before the retirement, as `finish` gives a job's: its exit status and both outputs, read to
their end once its group is retired, so that no reader still owes what came before. A leader the
retirement killed ends by signal 9, its status 128 + 9 as a shell reports it, and gives none, nor
does a command already collected or stopped. -/
def Feeding.finish {α : Type} (pending : IO.Ref (Option (Feeding α))) : IO (Option (Fed α)) := do
  let some job ← pending.get | return none
  pending.set none
  let waited ← IO.mkRef (none : Option UInt32)
  try
    try
      job.talk.kill
    finally
      waited.set (some (← job.talk.wait))
  finally
    discard <| IO.wait job.stdout
    discard <| IO.wait job.talk.stderr
  let some exitCode ← waited.get | return none
  if exitCode == 128 + 9 then
    return none
  let stdout ← IO.ofExcept (← IO.wait job.stdout)
  return some { exitCode, stdout, stderr := ← job.talk.errors }

/-- Retire the command's group before reaping its leader, whose reserved PID identifies the group
even when a descendant still holds a pipe, as `stop` retires a job's, and join both readers on
every path. -/
def Feeding.stop {α : Type} (pending : IO.Ref (Option (Feeding α))) : IO Unit := do
  if let some job← pending.get then
    pending.set none
    try
      try
        job.talk.kill
      finally
        discard job.talk.wait
    finally
      discard <| IO.wait job.stdout
      discard <| IO.wait job.talk.stderr

end Os.Shell.Command
