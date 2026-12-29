module

public import Os.WorldCode
public import Verify.Environment
import Os.CoreCode.Write
import Os.WorldCode.Checks.Guard
public import Linger.Display.CoreCode.Status
public import Linger.Display.CoreCode.Listing
import Linger.Selector.CoreCode.Picker
import Linger.App.CoreCode.Cli
import Linger.App.CoreCode.Client
public import Linger.App.CoreSpec.Commands
import Linger.Os.CoreCode.Env
import Linger.Session.CoreSpec
import Linger.Session.WorldCode.Paths
import Linger.Target.CoreCode.Name
public import ExactJSON.Codec
import ExactJSON.Solution.Read
public import ExactJSON.Solution.Render
public import Terminal.CoreCode.Render
import Std.Sync.Mutex
import Std.Async.System

public section

namespace Verify.Harness

open Os.Shell

def detachKey : ByteArray := ByteArray.mk #[0x1C]

private initialize recorded : IO.Ref Nat ←
  IO.mkRef 0

def recordFailure : IO Unit := recorded.modify (· + 1)

def failureCount : IO Nat := recorded.get

private structure Bearing where
  hangs : List String := []
  misreads : List (String × String) := []
  failures : List String := []
  checked : Bool := false

private initialize bearings : IO.Ref (List (UInt64 × Bearing)) ←
  IO.mkRef []

private def bearing : IO Bearing := do
  let thread ← IO.getTID
  bearings.modifyGet fun all =>
      match all.lookup thread with
      | some b => (b, (thread, { b with checked := true }) :: all.filter (·.1 != thread))
      | none => ({}, all)

private def beginWait : IO Unit := do
  let thread ← IO.getTID
  bearings.modify (·.filter fun (t, b) => t != thread || !b.checked)

private def bear (add : Bearing → Bearing) : IO Unit := do
  let thread ← IO.getTID
  bearings.modify fun all =>
      let earlier :=
        match all.lookup thread with
        | some b => if b.checked then {} else b
        | none => {}
      (thread, add earlier) :: all.filter (·.1 != thread)

def expect (cond : Bool) (name : String) : IO Unit := do
  let bears ← bearing
  if cond then
    printLine s!"PASS {name}"
  else
    let failures :=
      if bears.failures.isEmpty then ""
      else s!" [failed: {"; ".intercalate bears.failures.reverse}]"
    let hangs :=
      if bears.hangs.isEmpty then ""
      else s!" [hang guard expired: {"; ".intercalate bears.hangs.reverse}]"
    let misreads :=
      if bears.misreads.isEmpty then ""
      else s!" [read: {"; ".intercalate (bears.misreads.reverse.map (·.2))}]"
    printLine s!"FAIL {name}{failures}{hangs}{misreads}"
    recordFailure

def expectMeasured (measured cond : Bool) (name : String) : IO Unit := do
  if measured || !cond then
    expect cond name
  else
    printLine s!"SKIP {name}"

def inTime (round : Nat → (Bool → Bool → (Bool → IO Unit) → IO Unit) → IO Unit) : IO Unit := do
  for play in List.range 5 do
    let late ← IO.mkRef false
    round play fun soon held say =>
        if held && !soon && play < 4 then late.set true else say (held && soon)
    unless ← late.get do
      return

def prlimitPath : String := "/usr/bin/prlimit"

def nprocLimits (pid : UInt32) : IO (Option (String × String)) := do
  let out ←
    IO.Process.output
        { cmd := prlimitPath,
          args :=
            #["--pid", toString pid, "--nproc", "--raw", "--noheadings", "--output", "SOFT,HARD"] }
  match (out.stdout.trimAscii.toString.splitOn " ").filter (!·.isEmpty) with
  | [soft, hard] =>
    return some (soft, hard)
  | _ =>
    return none

def setNproc (pid : UInt32) (soft hard : String) : IO Bool := do
  let out ←
    IO.Process.output
        { cmd := prlimitPath, args := #["--pid", toString pid, s!"--nproc={soft}:{hard}"] }
  return out.exitCode == 0

def lowerNproc (pid : UInt32) : IO (Option (String × String)) := do
  let some (soft, hard) ← nprocLimits pid | return none
  return if ← setNproc pid "1" hard then some (soft, hard) else none

def finish : IO UInt32 := do
  let failures ← failureCount
  printLine s!"FAILURES: {failures}"
  return if failures == 0 then 0 else 1

def has (haystack needle : String) : Bool := haystack.contains needle

def escapedText (text : String) : String :=
  String.join <|
    text.toList.map fun c =>
      if 0x20 ≤ c.toNat && c.toNat < 0x7F then c.toString
      else
        let digits := (Nat.toDigits 16 c.toNat).map Char.toUpper
        "U+" ++ String.ofList (List.replicate (4 - digits.length) '0' ++ digits)

def waitFor (ms : Nat) (p : IO Bool) : IO Bool := do
  beginWait
  let deadline := (← monotonicMs) + ms
  let mut ok ← p
  while !ok && (← monotonicMs) < deadline do
    IO.sleep 50
    ok ← p
  return ok

def hangMs : Nat := Os.Checks.hangMs

def outlastMs : Nat := 2 * hangMs

def commandMs : Nat :=
  Linger.App.client.upgradeWaitMs + Linger.App.client.startWaitMs + Linger.App.client.takenWaitMs +
    hangMs

def hung (what : String) (ms : Nat := hangMs) : IO Unit := do
  let note := s!"{what}, not within {ms} ms"
  bear fun bears => { bears with hangs := note :: bears.hangs }
  printLine s!"hang guard expired: {note}"

def failed (what : String) : IO Unit := do
  bear fun bears => { bears with failures := what :: bears.failures }
  printLine s!"step failed: {what}"
  recordFailure

def await (what : String) (p : IO Bool) (ms : Nat := hangMs) : IO Bool := do
  let ok ← waitFor ms p
  unless ok do
    hung what ms
  return ok

def awaitBy {α : Type} (what : String) (act : Nat → IO α) (ms : Nat := hangMs) : IO (Option α) := do
  beginWait
  let deadline := (← monotonicMs) + ms
  try
    return some (← act deadline)
  catch _ =>
    if (← monotonicMs) ≥ deadline then
      hung what ms
    return none

private def pollSoon (ms : Nat) (p : IO Bool) : IO Bool := do
  let deadline := (← monotonicMs) + ms
  let mut ok ← p
  let mut pause : UInt32 := 1
  while !ok && (← monotonicMs) < deadline do
    IO.sleep pause
    pause := min 50 (2 * pause)
    ok ← p
  return ok

def settle : IO Unit := do
  let some upTo ← retireSentinel | return
  unless ← pollSoon hangMs (retiredFree upTo) do
    hung "each process forked before a descriptor was closed to run its program or end"

def closeEverywhere (fd : UInt32) : IO Unit := do
  close fd
  settle

def holdLock (mode : UInt32) (path : String) : IO Int64 := flock mode path

def lockFree (path : String) : IO Bool := return !(← lockHeld path)

def writeProgram (path : System.FilePath) (text : String) (mode : UInt32 := 0o755) : IO Unit := do
  IO.FS.writeFile path text
  chmod path.toString mode
  settle

def waitProcess {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg) (ms : Nat) :
    IO (Option UInt32) := do
  beginWait
  let code ← IO.mkRef none
  discard <|
      pollSoon ms do
        code.set (← child.tryWait)
        return (← code.get).isSome
  code.get

def reapOrKill {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg) (ms : Nat)
    (grace : Nat := 1000) : IO Unit := do
  let finished (budget : Nat) : IO Bool := do
    try
      return (← waitProcess child budget).isSome
    catch
    | .noSuchThing .. =>
      return true
    | err =>
      throw err
  if ← finished ms then
    return
  discard <| signalChild child.pid 9
  if ← finished grace then
    return
  discard <| signalChild child.pid 9
  discard (finished grace)

def waitOrKill {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg) (ms : Nat) :
    IO (Option UInt32) := do
  let code ← waitProcess child ms
  if code.isNone then
    reapOrKill child 0
  return code

def awaitProcess {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg) (what : String)
    (ms : Nat := hangMs) : IO (Option UInt32) := do
  let code ← waitOrKill child ms
  if code.isNone then
    hung what ms
  return code

def below (dir path : String) : Bool := path == dir || path.startsWith (dir ++ "/")

def settings : List String := ["HOME", "XDG_RUNTIME_DIR", "TMUX_TMPDIR", "LINGER_DIR"]

def setsIn (dirs : List String) (entries : ByteArray) : Bool :=
  (entries.toList.splitOn 0).any fun entry =>
    match (String.fromUTF8? (ByteArray.mk entry.toArray)).map (·.splitOn "=") with
    | some (key :: value) => settings.contains key && dirs.any (below · ("=".intercalate value))
    | _ => false

def environOf (pid : UInt32) : IO ByteArray := do
  try
    if ← procfs then
      return ← IO.FS.readBinFile s!"/proc/{pid}/environ"
    let out ←
      IO.Process.output
          { cmd := "ps", args := #["-E", "-ww", "-o", "command=", "-p", toString pid] }
    if out.exitCode != 0 then
      return .empty
    let words := (out.stdout.split Char.isWhitespace).toStringList.filter (· != "")
    return (String.join (words.map (· ++ "\x00"))).toUTF8
  catch _ =>
    return .empty

def ownIn (dirs : List String) (pid : UInt32) : IO Bool := do
  return setsIn dirs (← environOf pid)

structure Proc where
  state : Char
  parent : Nat
  group : Nat

def procOf (pid : UInt32) : IO (Option Proc) := do
  let words ←
    if ← procfs then
      let .ok bytes ← (IO.FS.readBinFile s!"/proc/{pid}/stat").toBaseIO | return none
      pure
          (((String.fromUTF8? ⟨(bytes.toList.reverse.takeWhile (· != 41)).reverse.toArray⟩).getD
                "").splitOn
            " ")
    else
      let out ←
        IO.Process.output
            { cmd := "ps",
              args := #["-o", "stat=", "-o", "ppid=", "-o", "pgid=", "-p", toString pid] }
      pure (out.stdout.trimAscii.toString.splitOn " ")
  match words.filter (· != "") with
  | state :: parent :: group :: _ =>
    let some parent := parent.toNat? | return none
    let some group := group.toNat? | return none
    return some { state := state.front, parent, group }
  | _ =>
    return none

def procWords (pid field keyword : String) : String :=
  s!"$(sed -n \"s/^{field}:[^0-9]*\\([0-9]*\\).*/\\1/p\" /proc/{pid}/status 2> /dev/null || " ++
    s!"ps -o {keyword}= -p {pid} | tr -d \" \")"

def stopped (pid : UInt32) : IO Bool := do
  return (← procOf pid).any (·.state == 'T')

def hasEnded (pid : UInt32) : IO Bool := do
  unless (← procOf pid).all (·.state == 'Z') do
    return false
  let threads ← (System.FilePath.readDir s!"/proc/{pid}/task").toBaseIO
  return (threads.toOption.getD #[]).size ≤ 1

def awaitListening {cfg : IO.Process.StdioConfig} (server : IO.Process.Child cfg)
    (readyPath what : String) : IO Bool := do
  let ready := System.FilePath.pathExists readyPath
  discard <| await s!"{readyPath} to exist" (return (← ready) || (← hasEnded server.pid))
  if ← ready then
    return true
  if ← hasEnded server.pid then
    failed s!"{what} ended before it listened"
  return false

def openatCall : Option String :=
  if System.Platform.target.startsWith "x86_64" then some "257"
  else if System.Platform.target.startsWith "aarch64" then some "56" else none

def waitsInOpen (pid : UInt32) : IO (Option Bool) := do
  let some openat := openatCall | return none
  let some threads := (← (System.FilePath.readDir s!"/proc/{pid}/task").toBaseIO).toOption
    | return none
  let mut read := false
  for thread in threads do
    let some call := (← (IO.FS.readFile (thread.path / "syscall")).toBaseIO).toOption | continue
    let some stat := (← (IO.FS.readFile (thread.path / "stat")).toBaseIO).toOption | continue
    read := true
    let state := (((stat.splitOn ")").getLastD "").trimAscii.toString.splitOn " ").headD ""
    if (call.splitOn " ").headD "" == openat && state == "S" then
      return some true
  return if read then some false else none

def awaitOpen (pid : UInt32) : IO Bool :=
  await s!"a thread of process {pid} to wait in its open of a FIFO"
    (return (← waitsInOpen pid) != some false)

def stopMs : Nat := 3000

structure Hold (α : Type) where
  result : α
  taken : Bool
  outlasted : Bool
  released : Bool

def whileHeld {α : Type} (hold release : IO Bool) (ms : Nat) (action : IO α) : IO (Hold α) := do
  let released ← IO.mkRef false
  let (taken, task, outlasted) ←
    try
      let taken ← hold
      let task ← IO.asTask action Task.Priority.dedicated
      IO.sleep ms.toUInt32
      pure (taken, task, !(← IO.hasFinished task))
    finally
      released.set (← release)
  return { result := ← IO.ofExcept (← IO.wait task), taken, outlasted, released := ← released.get }

def whileStopped {α : Type} (held : Pin) (ms : Nat) (action : IO α) : IO (Hold α) :=
  whileHeld
    (do
      unless ← held.signal sigstop do
        throw (IO.userError s!"process {held.pid} had ended before it could be stopped")
      await s!"process {held.pid} to stop" (stopped held.pid))
    (do
      discard <| held.signal sigcont
      await s!"process {held.pid} to run again" (return !(← stopped held.pid)))
    ms action

def nameTry (dir id : String) : IO (IO Bool × IO Bool) := do
  let held ← IO.mkRef ([] : List Int64)
  let release : IO Bool := do
    let fds ← held.modifyGet fun fds => (fds, [])
    for fd in fds.reverse do
      if fd ≥ 0 then
        close fd.toUInt64.toUInt32
    if fds.any (· ≥ 0) then
      settle
    return !fds.isEmpty && fds.all (· ≥ 0)
  let attempt : IO Bool := do
    IO.FS.createDirAll s!"{dir}/.locks"
    held.set (← [s!"{dir}/{id}.lock", s!"{dir}/.locks/{id}.lock"].mapM (holdLock 0o600))
    return (← held.get).all (· ≥ 0)
  return (attempt, release)

def nameHold (dir id : String) : IO (IO Bool × IO Bool) := do
  let (attempt, release) ← nameTry dir id
  let hold : IO Bool :=
    await s!"the locks of {id} to be free" do
      if ← attempt then
        return true
      discard release
      return false
  return (hold, release)

def observedBy (deadline : Nat) (p : IO Bool) : IO Bool := do
  repeat
    let held ← p
    if (← monotonicMs) ≥ deadline then
      return false
    if held then
      return true
    IO.sleep 50
  return false

def socketsHeld (pid : UInt32) : IO (Option Nat) := do
  let listed ← IO.Process.output { cmd := "ls", args := #["-l", s!"/proc/{pid}/fd"] }
  if listed.exitCode == 0 then
    return some ((listed.stdout.splitOn "\n").filter (has · "socket:")).length
  try
    let out ←
      IO.Process.output { cmd := "lsof", args := #["-a", "-p", toString pid, "-U", "-F", "f"] }
    if out.exitCode > 1 then
      return none
    return some ((out.stdout.splitOn "\n").filter (·.startsWith "f")).length
  catch _ =>
    return none

def acceptWithin (lfd : UInt32) (ms : Nat) : IO (Option UInt32) := do
  let deadline := (← monotonicMs) + ms
  while (← monotonicMs) < deadline do
    let fd ← accept lfd
    if fd ≥ 0 then
      return some fd.toUInt64.toUInt32
    IO.sleep 20
  return none

private initialize sideBySide : IO.Ref Nat ←
  IO.mkRef 0

private def besideOneAnother {α : Type} (act : IO α) : IO α := do
  sideBySide.modify (· + 1)
  try
    act
  finally
    sideBySide.modify (· - 1)

def parallel {α : Type} (limit : Nat) (jobs : List (IO α)) (done : Except IO.Error α → IO Unit) :
    IO Unit :=
  besideOneAnother do
    let mut pending := jobs
    let mut active : List (Task (Except IO.Error α)) := []
    repeat
      while active.length < max limit 1 do
        let job :: rest := pending | break
        pending := rest
        active := (← job.asTask .dedicated) :: active
      let task :: rest := active | break
      let (result, remaining) ← IO.waitAny' (task :: rest)
      active := remaining
      done result

private initialize launchMutex : Std.Mutex Unit ←
  Std.Mutex.new ()

def launch {α : Type} (act : IO α) : IO α := launchMutex.atomically fun _ => act

def heldRemotes (dir home : String) :
    IO (Bool × String × String × IO.FS.Handle × IO.Process.Child ⟨.null, .null, .null⟩) := do
  IO.FS.createDirAll s!"{home}/.config/linger"
  let remotes := s!"{home}/.config/linger/remotes"
  let made ← IO.Process.output { cmd := "mkfifo", args := #[remotes] }
  let opened := s!"{dir}/remotes.opened"
  let ran := s!"{dir}/transport.ran"
  let transport := s!"{dir}/transport.sh"
  IO.FS.writeFile transport s!": > '{ran}'\nexec cat > /dev/null\n"
  let feeder ←
    launch <|
        IO.Process.spawn
          { cmd := "/bin/sh",
            args :=
              #["-c", "exec 3>\"$1\"; : > \"$2\"; read go; printf 'far /bin/sh %s\\n' \"$3\" >&3",
                "feeder", remotes, opened, transport],
            stdin := .piped, stdout := .null, stderr := .null }
  let (go, feed) ← feeder.takeStdin
  return (made.exitCode == 0, opened, ran, go, feed)

def feedFifo (source fifo : String) : IO (Option UInt32) := do
  let feed ←
    launch <|
        IO.Process.spawn
          { cmd := "sh", args := #["-c", s!"cat '{source}' > '{fifo}'"], stdin := .null,
            stdout := .null, stderr := .null }
  waitOrKill feed hangMs

def plantFifo (path : String) : IO Bool :=
  await s!"a FIFO to take the place of {path}" do
    return (← IO.Process.output { cmd := "mkfifo", args := #[path] }).exitCode == 0

def setAside (fifo : String) : IO Bool := do
  match ← (IO.FS.rename fifo s!"{fifo}.held").toBaseIO with
  | .ok () =>
    return true
  | .error _ =>
    return false

def readFifo (fifo sink : String) : IO (Option UInt32) := do
  unless ← setAside fifo do
    return none
  let held := s!"{fifo}.held"
  try
    let reader ←
      launch <|
          IO.Process.spawn
            { cmd := "/bin/sh", args := #["-c", "exec cat \"$1\" > \"$2\"", "sh", held, sink],
              stdin := .null, stdout := .null, stderr := .null }
    awaitProcess reader s!"a write to give the FIFO {fifo} its bytes"
  finally
    discard <| (IO.FS.removeFile held).toBaseIO

def freeFifo (fifo : String) : IO Unit := do
  let held := s!"{fifo}.held"
  let planted ←
    match ← (System.FilePath.mk fifo).symlinkMetadata.toBaseIO with
    | .ok stat =>
      pure (stat.type == .other)
    | .error _ =>
      pure false
  if planted then
    if ← setAside fifo then
      let reader ←
        launch <|
            IO.Process.spawn
              { cmd := "/bin/sh", args := #["-c", "exec cat \"$1\" > /dev/null", "sh", held],
                stdin := .null, stdout := .null, stderr := .null }
      reapOrKill reader 2000
  discard <| (IO.FS.removeFile held).toBaseIO

def standFor (report : String) : IO UInt32 := do
  let lock := s!"{report}.wait"
  let held ← holdLock Linger.Os.Env.fileMode lock
  if held < 0 then
    throw (IO.userError s!"another process holds the wait lock {lock}")
  let wait := held.toUInt64.toUInt32
  try
    IO.FS.writeFile s!"{report}.ticket" ""
  catch err =>
    close wait
    throw err
  return wait

def together (groups : List (IO Unit)) : IO Unit :=
  besideOneAnother do
    let tasks ← groups.mapM (·.asTask .dedicated)
    let mut failed : Option IO.Error := none
    for task in tasks do
      if let .error err← IO.wait task then
        if failed.isNone then
          failed := some err
    if let some err := failed then
      throw err

def withVariables {α : Type} (values : Array (String × Option String)) (action : IO α) : IO α := do
  if (← sideBySide.get) != 0 then
    throw <|
        IO.userError
          "a check changed the process's environment while checks ran at once; run it alone"
  let previous ← values.mapM fun (key, _) => return (key, ← IO.getEnv key)
  let set := fun (key, value) =>
    match value with
    | some value => Std.Async.System.setEnvVar key value
    | none => Std.Async.System.unsetEnvVar key
  try
    values.forM set
    action
  finally
    previous.forM set

def findFrom (needle : List UInt8) (i : Nat) : List UInt8 → Option Nat
  | [] => if needle.isEmpty then some i else none
  | h :: t => if needle.isPrefixOf (h :: t) then some i else findFrom needle (i + 1) t

def findBytes (hay : ByteArray) (needle : List UInt8) : Option Nat := findFrom needle 0 hay.toList

def findText (hay : ByteArray) (needle : String) : Option Nat := findBytes hay needle.toUTF8.toList

def hasBytes (hay : ByteArray) (needle : List UInt8) : Bool := (findBytes hay needle).isSome

def startsWithBytes (hay : ByteArray) (needle : List UInt8) : Bool :=
  hay.toList.take needle.length == needle

def hasText (hay : ByteArray) (needle : String) : Bool := hasBytes hay needle.toUTF8.toList

def titledAfter (shown : ByteArray) (mark : String) : Bool :=
  match findText shown mark with
  | some i =>
    let after := shown.extract (i + mark.utf8ByteSize) shown.size
    startsWithBytes after [0x1B, 0x5D, 0x32, 0x3B] && after.toList.getLast? == some 0x07
  | none => false

def tempRoot : IO System.FilePath := do
  return System.FilePath.mk (((← IO.getEnv "TMPDIR").filter (!·.isEmpty)).getD "/tmp")

def normalPath (cwd path : String) : String :=
  let whole := if path.startsWith "/" then path else s!"{cwd}/{path}"
  let kept :=
    (whole.splitOn "/").foldl
      (fun kept part =>
        if part.isEmpty || part == "." then kept
        else if part == ".." then kept.drop 1 else part :: kept)
      ([] : List String)
  "/" ++ "/".intercalate kept.reverse

def entriesWith (base : List (List UInt8)) (env : Array (String × Option String)) :
    List (List UInt8) :=
  env.foldl
    (fun entries (name, value) =>
      let key := name.toUTF8.data.toList ++ [61]
      let rest := entries.filter fun entry => !key.isPrefixOf entry
      match value with
      | some text => rest ++ [key ++ text.toUTF8.data.toList]
      | none => rest)
    base

def printfBytes (format : String) : List UInt8 :=
  match format.splitOn "\\" with
  | [] => []
  | first :: rest =>
    first.toUTF8.data.toList ++
      rest.flatMap fun piece =>
        let digits := (piece.toList.takeWhile fun c => '0' ≤ c && c ≤ '7').take 3
        let value := digits.foldl (fun n c => n * 8 + (c.toNat - '0'.toNat)) 0
        (if digits.isEmpty then [92] else [value.toUInt8]) ++
          (String.ofList (piece.toList.drop digits.length)).toUTF8.data.toList

def placesOf (cwd : String) (entries : List (List UInt8)) : IO (Except String (String × String)) :=
  do
  let host := Linger.Target.Name.sanitize (← Os.Shell.gethostname)
  let account ← Os.Shell.accountHome
  let uid ← Os.Shell.getuid
  let read (policy : Option (List UInt8) → Linger.Os.Env.PathRead) (name : String) :
    Except String (Option String) := (policy (Linger.Session.Start.valueOf entries name)).value name
  return do
    let dir ← read Linger.Os.Env.pathOf "LINGER_DIR"
    let runtime ←
      if dir.isSome then
        pure none
      else
        read Linger.Os.Env.xdgOf "XDG_RUNTIME_DIR"
    let stateHome ←
      if dir.isSome then
        pure none
      else
        read Linger.Os.Env.xdgOf "XDG_STATE_HOME"
    let home ←
      if dir.isSome || stateHome.isSome then
        pure none
      else
        (Linger.Os.Env.homeDir · (some account)) <$> read Linger.Os.Env.pathOf "HOME"
    let state ←
      Linger.Session.Shell.Paths.Place.ofState (Linger.Os.Env.stateDir dir stateHome home host)
    let sockets := Linger.Session.Shell.Paths.Place.ofSockets dir runtime uid
    return (normalPath cwd sockets.path, normalPath cwd state.path)

def ownPlaces : IO (List String) := do
  let cwd := (← IO.currentDir).toString
  let entries := (← startedEnviron).toList.map (·.data.toList)
  let absolute (name : String) : Option String :=
    ((Linger.Session.Start.valueOf entries name).bind fun bytes =>
          String.fromUTF8? bytes.toByteArray).filter
      (·.startsWith "/")
  let account := (some (← Os.Shell.accountHome)).filter (·.startsWith "/")
  let fallback := (Linger.Session.Shell.Paths.Place.ofSockets none none (← Os.Shell.getuid)).path
  let named :=
    [absolute "LINGER_DIR", (absolute "XDG_RUNTIME_DIR").map (s!"{·}/linger"),
          (absolute "XDG_STATE_HOME").map (s!"{·}/linger"),
          (absolute "HOME").map (s!"{·}/.local/state/linger"),
          account.map (s!"{·}/.local/state/linger")].filterMap
      id
  let reached ←
    match ← placesOf cwd entries with
    | .ok (sockets, state) =>
      pure [sockets, state]
    | .error _ =>
      pure []
  return (fallback :: named ++ reached).map (normalPath cwd)

def inScratch (own : List String) (path : String) : IO Bool := do
  let roots := [normalPath "/" (← tempRoot).toString, socketRoot.toString]
  return roots.any (fun root => path != root && below root path) &&
      !own.any fun dir => below dir path || below path dir

def guardEntries (what cwd : String) (entries : List (List UInt8)) : IO Unit := do
  let .ok (sockets, state) ← placesOf cwd entries | return
  let own ← ownPlaces
  for (kind, dir) in [("sockets", sockets), ("state", state)] do
    unless ← inScratch own dir do
      throw <|
          IO.userError
            s!"refusing to start {what}: it would keep its {kind} in {dir}, outside the suites' \
              scratch"

def guardRun (what : String) (cwd : Option String) (env : Array (String × Option String))
    (inherit : Bool := true) : IO Unit := do
  let here := (← IO.currentDir).toString
  let base ←
    if inherit then
      (·.toList.map (·.data.toList)) <$> Os.Shell.environ
    else
      pure []
  guardEntries what ((cwd.map (normalPath here)).getD here) (entriesWith base env)

def spawnGuarded (args : IO.Process.SpawnArgs) : IO (IO.Process.Child args.toStdioConfig) := do
  guardRun args.cmd (args.cwd.map (·.toString)) args.env args.inheritEnv
  IO.Process.spawn args

def outputGuarded (args : IO.Process.SpawnArgs) (input? : Option String := none) :
    IO IO.Process.Output := do
  guardRun args.cmd (args.cwd.map (·.toString)) args.env args.inheritEnv
  IO.Process.output args input?

def spawnPtyGuarded (cols rows : UInt32) (cwd prog : String) (args : Array String)
    (reset : SpawnReset := {}) (env : Option (Array ByteArray) := none) : IO (UInt32 × UInt32) := do
  let entries ←
    match env with
    | some entries =>
      pure entries
    | none =>
      Os.Shell.environ
  guardEntries prog (normalPath (← IO.currentDir).toString cwd) (entries.toList.map (·.data.toList))
  spawnPty cols rows cwd prog args reset env

def startKept (cmd : String) (args : Array String) (isolated : Bool)
    (env : Array (String × Option String) := #[]) (cwd : Option String := none) :
    IO Os.Shell.Piped := do
  let unsets := env.filterMap fun (name, value) => if value.isNone then some name else none
  let sets := env.filterMap fun (name, value) => value.map (s!"{name}={·}")
  let changed :=
    if env.isEmpty then (cmd, args)
    else ("/usr/bin/env", unsets.flatMap (#["-u", ·]) ++ sets ++ #[cmd] ++ args)
  let (prog, words) :=
    match cwd with
    | some dir => ("/bin/sh", #["-c", "cd -- \"$0\" && exec \"$@\"", dir, changed.1] ++ changed.2)
    | none => changed
  match ← Os.Shell.trySpawnPiped prog words isolated with
  | .ok child =>
    Os.Shell.close child.input
    return child
  | .error failure =>
    throw (IO.userError s!"could not start {cmd}: {failure.why}")

def spawnKept (cmd : String) (args : Array String) (isolated : Bool)
    (env : Array (String × Option String) := #[]) (cwd : Option String := none) :
    IO Os.Shell.Piped := do
  guardRun cmd cwd env
  startKept cmd args isolated env cwd

def drainKept (fd : UInt32) : IO (Task (Except IO.Error ByteArray)) :=
  IO.asTask (prio := .dedicated) do
    try
      let mut bytes := ByteArray.empty
      repeat
        let some chunk ← Os.Shell.read fd 65536 | break
        bytes := bytes ++ chunk
      return bytes
    finally
      Os.Shell.close fd

def retireKept (child : Os.Shell.Piped) : IO Unit := do
  try
    discard <| signalChild child.pid 9
    discard <| waitFor hangMs (return (← reapNohang child.pid) != .running)
  finally
    Os.Shell.close child.output
    Os.Shell.close child.errors

def connectedOr (who : String) : Except Os.Connect.Failure UInt32 → IO UInt32
  | .ok fd => pure fd
  | .error why => throw (IO.userError s!"{who} could not connect ({reprStr why})")

structure Env where
  bin : String
  dir : String
  home : String
  unpassed : Array String

def Env.homeEnv (e : Env) : Array (String × String) := homeVariables e.home

def Env.sourceEnv (e : Env) : Array (String × String) :=
  #[("TMUX", s!"{e.dir}/no-tmux-server,0,0"), ("TMUX_TMPDIR", e.dir)]

def Env.fallbackEnv (e : Env) : Array (String × String) :=
  #[("XDG_RUNTIME_DIR", s!"{e.dir}/xdg-run")]

def Env.procEnv (e : Env) : Array (String × Option String) :=
  e.unpassed.map (·, none) ++
    #[("LINGER_DIR", some e.dir), ("SHELL", some "/bin/sh"), ("TERM", some "xterm-256color")] ++
    (e.homeEnv ++ e.sourceEnv ++ e.fallbackEnv).map fun (k, v) => (k, some v)

def Env.at (bin dir home : String) : IO Env := do
  let e := { bin, dir, home, unpassed := ← unpassedNames }
  guardRun "the suite's linger" (some home) e.procEnv
  IO.FS.createDirAll (System.FilePath.mk home)
  return e

def Env.dirOf (slug : String) (pid : UInt32) : System.FilePath :=
  socketRoot / s!"linger-{slug}-{pid}"

def Env.make (slug : String) : IO Env := do
  let cwd ← IO.currentDir
  let bin := (cwd / ".lake" / "build" / "bin" / "linger").toString
  let pid ← getpid
  let envDir ← IO.getEnv "LINGER_TEST_DIR"
  let dir ←
    match envDir with
    | some d =>
      pure <| if (System.FilePath.mk d).isAbsolute then d else (cwd / d).toString
    | none =>
      (·.toString) <$> makeOwn (Env.dirOf slug pid)
  Env.at bin dir s!"{dir}/home"

def Env.apart (e : Env) (name : String) : IO Env := do
  let dir := (← makeOwn (System.FilePath.mk e.dir / name)).toString
  return { e with dir }

def makeClosed (dir : String) : IO Unit := do
  IO.FS.createDirAll (System.FilePath.mk dir)
  chmod dir 0o700

def Env.ptyEnv (e : Env) : Array String :=
  #[s!"LINGER_DIR={e.dir}", "SHELL=/bin/sh", "TERM=xterm-256color"] ++
    (e.homeEnv ++ e.sourceEnv ++ e.fallbackEnv).map fun (k, v) => s!"{k}={v}"

def Env.ptyEnvWith (e : Env) (extra : Array String := #[]) : IO (Array ByteArray) := do
  let nameOf (entry : List UInt8) : List UInt8 := entry.takeWhile (· != 61)
  let passed := passedOn.map (·.toUTF8.data.toList)
  let mut entries :=
    ((← Os.Shell.environ).toList.map (·.data.toList)).filter (passed.contains <| nameOf ·)
  for word in e.ptyEnv ++ extra do
    let entry := word.toUTF8.data.toList
    entries := entries.filter (nameOf · != nameOf entry)
    if entry.contains 61 then
      entries := entries ++ [entry]
  return (entries.map List.toByteArray).toArray

structure Client where
  pid : UInt32
  fd : UInt32

def Env.spawnEnv (e : Env) (extra : Array String) (args : Array String) (cols : UInt32 := 80)
    (rows : UInt32 := 24) : IO Client := do
  let env ← e.ptyEnvWith extra
  let (pid, fd) ← launch (spawnPtyGuarded cols rows e.home e.bin args (env := some env))
  return { pid, fd }

def Env.spawn (e : Env) (args : Array String) (cols : UInt32 := 80) (rows : UInt32 := 24) :
    IO Client := e.spawnEnv #[] args cols rows

def drain (fd : UInt32) (ms : Nat) : IO ByteArray := do
  let deadline := (← monotonicMs) + ms
  let mut acc := ByteArray.empty
  while (← monotonicMs) < deadline do
    let revs ← poll #[fd] #[POLLIN] 100
    if revs[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) == 0 then
      continue
    match ← read fd 65536 with
    | none =>
      return acc
    | some bs =>
      acc := acc ++ bs
  return acc

def drainUntilEnd (fd : UInt32) (ms : Nat := hangMs) : IO (ByteArray × Bool) := do
  let deadline := (← monotonicMs) + ms
  let mut acc := ByteArray.empty
  while (← monotonicMs) < deadline do
    let revs ← poll #[fd] #[POLLIN] 100
    if revs[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) == 0 then
      continue
    match ← read fd 65536 with
    | none =>
      return (acc, true)
    | some bs =>
      acc := acc ++ bs
  return (acc, false)

def drainToEnd (fd : UInt32) (what : String) (ms : Nat := hangMs) : IO ByteArray := do
  let (acc, ended) ← drainUntilEnd fd ms
  unless ended do
    hung what ms
  return acc

def drainStr (fd : UInt32) (ms : Nat) : IO String := do
  return String.fromUTF8? (← drain fd ms) |>.getD ""

def Client.put (c : Client) (bytes : ByteArray) (what : String) (ms := hangMs) : IO Bool := do
  setNonblock c.fd
  let mut off : Nat := 0
  let mut deadline := (← monotonicMs) + ms
  repeat
    match Os.Write.next bytes.size off (← write c.fd bytes (USize.ofNat off)) with
    | .write to =>
      off := to
      deadline := (← monotonicMs) + ms
    | .await =>
      if (← monotonicMs) ≥ deadline then
        hung what ms
        return false
      let _ ← poll #[c.fd] #[POLLOUT] 50
    | .done =>
      return true
    | .gone =>
      return false
  return false

def Client.type (c : Client) (s : String) : IO Unit := do
  discard <| c.put s.toUTF8 s!"the client to take the keys {s.quote}"

def Client.paste (c : Client) (s : String) (what := "the client to take a paste") (ms := hangMs) :
    IO Bool := c.put s.toUTF8 what ms

def Client.fill (c : Client) (bytes : ByteArray) (quietMs : Nat) : IO Nat := do
  setNonblock c.fd
  let mut off : Nat := 0
  let mut deadline := (← monotonicMs) + quietMs
  repeat
    match Os.Write.next bytes.size off (← write c.fd bytes (USize.ofNat off)) with
    | .write to =>
      off := to
      deadline := (← monotonicMs) + quietMs
    | .await =>
      if (← monotonicMs) ≥ deadline then
        return off
      let _ ← poll #[c.fd] #[POLLOUT] 50
    | .done =>
      return bytes.size
    | .gone =>
      return off
  return off

def Client.detach (c : Client) : IO Unit := do
  discard <| c.put detachKey "the client to take the detach key"

def Client.resize (c : Client) (cols rows : UInt32) : IO Unit := winsizeSet c.fd cols rows

def Client.readUntil (c : Client) (acc : IO.Ref ByteArray) (ready : ByteArray → Bool) (start : Nat)
    (ms : Nat) : IO (Bool × Bool) := do
  let deadline := (← monotonicMs) + ms
  let holds : IO Bool := do
    let bytes ← acc.get
    return ready (bytes.extract start bytes.size)
  while !(← holds) do
    if (← monotonicMs) ≥ deadline then
      return (false, true)
    let revs ← poll #[c.fd] #[POLLIN] 50
    if revs[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0 then
      match ← read c.fd 65536 with
      | none =>
        return (← holds, false)
      | some bs =>
        acc.modify (· ++ bs)
  return (true, false)

def Client.collect (c : Client) (acc : IO.Ref ByteArray) (ms : Nat) : IO Unit := do
  discard <| c.readUntil acc (fun _ => false) 0 ms

def Client.awaitText (c : Client) (acc : IO.Ref ByteArray) (ready : ByteArray → Bool) (start := 0)
    (what := "the client's output") (ms := hangMs) : IO Bool := do
  let (held, late) ← c.readUntil acc ready start ms
  if late then
    hung what ms
  return held

def Client.awaitFrame (c : Client) (what : String) : IO Bool := do
  c.awaitText (← IO.mkRef ByteArray.empty) (hasBytes · Terminal.Render.syncEnd) (what := what)

def Client.awaitNeedle (c : Client) (needle : String) (ms := hangMs) : IO Bool := do
  let pattern := needle.toUTF8
  let deadline := (← monotonicMs) + ms
  let mut tail := ByteArray.empty
  while (← monotonicMs) < deadline do
    let revs ← poll #[c.fd] #[POLLIN] 50
    if revs[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) == 0 then
      continue
    match ← read c.fd 65536 with
    | none =>
      return false
    | some bs =>
      let window := tail ++ bs
      if hasBytes window pattern.toList then
        return true
      tail := window.extract (window.size - min window.size (pattern.size - 1)) window.size
  hung s!"the client's output to show {needle}" ms
  return false

def Client.reap (c : Client) (ms : Nat := hangMs) : IO Int64 := do
  let deadline := (← monotonicMs) + ms
  let mut status : Int64 := -1
  while status == -1 && (← monotonicMs) < deadline do
    status ←
      try
        waitpidNohang c.pid
      catch _ =>
        pure 0
    if status == -1 then
      IO.sleep 20
  return status

def Client.awaitExit (c : Client) (what := "the client to exit") : IO Int64 := do
  let status ← c.reap hangMs
  if status == -1 then
    hung what
  return status

def endingWithin (pid : UInt32) (ms : Nat) : IO (Option Reaped × Bool) := do
  let ended ← IO.mkRef (none : Option Reaped)
  let over ←
    waitFor ms do
        match ← reapNohang pid with
        | .running =>
          return false
        | .unreapable =>
          return true
        | how =>
          ended.set (some how)
          return true
  return (← ended.get, !over)

def endingOf (pid : UInt32) (ms : Nat := hangMs) : IO (Option Reaped) := do
  return (← endingWithin pid ms).1

def awaitEnding (pid : UInt32) (what := "the process to end") : IO (Option Reaped) := do
  let (ended, running) ← endingWithin pid hangMs
  if running then
    hung what
  return ended

def fixtureEnv : Array (String × Option String) :=
  #[("GIT_DIR", none), ("GIT_WORK_TREE", none), ("GIT_INDEX_FILE", none),
    ("GIT_CONFIG_GLOBAL", some "/dev/null"), ("GIT_CONFIG_SYSTEM", some "/dev/null")]

def holdFilter (repo : System.FilePath) (path : String) : IO Unit := do
  let mark := fun (name : String) => s!"'{repo / ".git" / name}'"
  IO.FS.writeFile (repo / ".git" / "hold.sh")
      s!"if [ -e {mark "armed"} ]; then\n  : > {mark "compared"}\n\
       \x20 if [ -e {mark "index.lock"} ]; then\n    : > {mark "held"}\n\
       \x20   sleep {outlastMs / 1000}\n  fi\nfi\nexec cat\n"
  IO.FS.writeFile (repo / ".gitattributes") s!"{path} filter=hold\n"
  let out ←
    IO.Process.output
        { cmd := "git", args := #["config", "filter.hold.clean", s!"sh {mark "hold.sh"}"],
          cwd := some repo.toString, env := fixtureEnv }
  unless out.exitCode == 0 do
    throw (IO.userError s!"hold filter setup (git config): {out.stderr}")

structure HeldRun where
  ended : Option UInt8
  out : String
  err : String
  compared : Bool
  held : Bool
  locked : Bool

def heldRun (repo : System.FilePath) (cmd : String) (args : Array String) : IO HeldRun := do
  let git := repo / ".git"
  IO.FS.writeFile (git / "armed") ""
  let child ← spawnKept cmd args true (env := fixtureEnv) (cwd := some repo.toString)
  let stdout ← drainKept child.output
  let stderr ← drainKept child.errors
  let ended ← IO.mkRef (none : Option UInt8)
  try
    discard <|
        await s!"{cmd} to end, or to be held holding the index's lock" do
          if ← (git / "held").pathExists then
            return true
          match ← peekNohang child.pid with
          | .running =>
            return false
          | .exited code =>
            ended.set (some code)
            return true
          | _ =>
            return true
  finally
    if (← peekNohang child.pid) == .running then
      try
        discard <| signalGroup child.pid 9
      catch _ =>
        pure ()
  let text (read : Task (Except IO.Error ByteArray)) : IO String := do
    return ((← IO.wait read).toOption.bind String.fromUTF8?).getD ""
  let out ← text stdout
  let err ← text stderr
  discard <| awaitEnding child.pid s!"{cmd} to be reaped"
  return {
      ended := (← ended.get), out, err, compared := (← (git / "compared").pathExists)
      held := (← (git / "held").pathExists), locked := (← (git / "index.lock").pathExists) }

def Client.ending (c : Client) (ms : Nat := hangMs) : IO (Option Reaped) := endingOf c.pid ms

def Client.awaitEnding (c : Client) (what := "the client to end") : IO (Option Reaped) :=
  Verify.Harness.awaitEnding c.pid what

def Client.bye (c : Client) (sendDetach : Bool := true) : IO Unit := do
  if sendDetach then
    try
      c.detach
    catch _ =>
      pure ()
    let _ ← c.reap 600
  try
    Os.Shell.close c.fd
  catch _ =>
    pure ()
  let _ ← c.reap
  pure ()

def Env.cliEnv (e : Env) (extra : Array (String × Option String)) (args : Array String) :
    IO (UInt32 × String × String) := do
  let child ←
    launch
        (spawnGuarded
          { cmd := e.bin, args, cwd := some e.home, env := e.procEnv ++ extra, stdin := .null,
            stdout := .piped, stderr := .piped })
  let out ← IO.asTask child.stdout.readToEnd Task.Priority.dedicated
  let err ← IO.asTask child.stderr.readToEnd Task.Priority.dedicated
  match ← waitOrKill child commandMs with
  | some code =>
    return (code, ← IO.ofExcept (← IO.wait out), ← IO.ofExcept (← IO.wait err))
  | none =>
    hung s!"linger {" ".intercalate args.toList} to end" commandMs
    recordFailure
    return (137, "", "")

def Env.cli (e : Env) (args : Array String) : IO (UInt32 × String × String) := e.cliEnv #[] args

def Env.quickly (e : Env) (extra : Array (String × Option String)) (args : Array String)
    (boundMs : Nat) : IO ((UInt32 × String × String) × Bool) := do
  let mut last := (0, "", "")
  for _ in [0:3] do
    let start ← monotonicMs
    last ← e.cliEnv extra args
    if (← monotonicMs) < start + boundMs then
      return (last, true)
  return (last, false)

def Env.cliBytes (e : Env) (extra : Array (String × Option String))
    (bytes : Array (String × String)) (args : Array String) : IO (UInt32 × String × String) := do
  let inherited ← (·.toList.map (·.data.toList)) <$> Os.Shell.environ
  let entries :=
    bytes.foldl
      (fun entries (name, format) =>
        let key := name.toUTF8.data.toList ++ [61]
        entries.filter (fun entry => !key.isPrefixOf entry) ++ [key ++ printfBytes format])
      (entriesWith inherited (e.procEnv ++ extra))
  guardEntries s!"linger {" ".intercalate args.toList}" e.home entries
  let sets :=
    bytes.toList.map fun (name, format) => s!"{name}=\"$(printf '{format}')\"; export {name}; "
  { e with bin := "/bin/sh" }.cliEnv extra
      (#["-c", String.join sets ++ "exec \"$0\" \"$@\"", e.bin] ++ args)

def rawEntry (name : String) (bytes : List UInt8) : ByteArray :=
  (name.toUTF8.data.toList ++ [61] ++ bytes).toByteArray

def Env.typeInStatus (e : Env) (extra : Array (String × Option String)) (name : String)
    (words : Array String) : IO (UInt32 × String × String) := do
  let resumed ← e.cliEnv extra #["resume", name]
  if resumed.1 == 127 then
    let shell :=
      match (extra.find? (·.1 == "SHELL")).bind (·.2) with
      | some program => if program.isEmpty then "/bin/sh" else program
      | none => "/bin/sh"
    let started ← e.cliEnv extra #["start", name, shell]
    if started.1 != 0 then
      return started
  else if resumed.1 != 0 then
    return resumed
  e.cliEnv extra #["send", name, String.intercalate " " words.toList ++ "\n"]

def Env.typeInEnv (e : Env) (extra : Array (String × Option String)) (name : String)
    (words : Array String) : IO Unit := do
  let (code, _, err) ← e.typeInStatus extra name words
  unless code == 0 do
    failed s!"typing into {name}, exit {code}: {err.trimAscii.toString.replace "\n" "; "}"

def Env.typeIn (e : Env) (name : String) (words : Array String) : IO Unit :=
  e.typeInEnv #[] name words

def Env.out (e : Env) (args : Array String) : IO String := do
  return (← e.cli args).2.1

def Env.cliTimeout (e : Env) (args : Array String) (ms : Nat := hangMs) :
    IO (Option (UInt32 × String × String)) := do
  let child ←
    launch
        (spawnGuarded
          { cmd := e.bin, args, cwd := some e.home, env := e.procEnv, stdin := .null,
            stdout := .piped, stderr := .piped })
  let out ← IO.asTask child.stdout.readToEnd Task.Priority.dedicated
  let err ← IO.asTask child.stderr.readToEnd Task.Priority.dedicated
  let code ← waitOrKill child ms
  match code with
  | none =>
    hung s!"linger {" ".intercalate args.toList} to end" ms
    return none
  | some c =>
    return some (c, ← IO.ofExcept (← IO.wait out), ← IO.ofExcept (← IO.wait err))

structure Ask where
  args : Array String
  says : String
  input : String := ""
  extra : Array (String × Option String) := #[]

structure HeldUp where
  args : String
  waited : Bool
  code : Option UInt32
  out : String
  err : String

def Env.heldUp (e : Env) (asks : List Ask) (ms : Nat) (release : IO Unit) : IO (List HeldUp) := do
  let began ← monotonicMs
  let running ←
    asks.mapM fun ask => do
        let child ←
          launch
              (spawnGuarded
                { cmd := e.bin, args := ask.args, cwd := some e.home, env := e.procEnv ++ ask.extra,
                  stdin := .piped, stdout := .piped, stderr := .piped })
        let (input, rest) ← child.takeStdin
        let child : IO.Process.Child ⟨.null, .piped, .piped⟩ := rest
        try
          input.putStr ask.input
          input.flush
        catch _ =>
          pure ()
        let said ← IO.mkRef ""
        let lines : IO Unit := do
          repeat
            let line ← child.stderr.getLine
            if line.isEmpty then
              break
            said.modify (· ++ line)
        let err ← IO.asTask lines Task.Priority.dedicated
        let out ← IO.asTask child.stdout.readToEnd Task.Priority.dedicated
        return (ask, child, said, err, out)
  let waited ←
    try
      for (ask, child, said, _, _) in running do
        discard <|
            await s!"linger {" ".intercalate ask.args.toList} to say that it waits"
              (return has (← said.get) ask.says || (← hasEnded child.pid))
      discard <| waitFor (began + ms - (← monotonicMs)) (return false)
      running.mapM fun (ask, child, said, _, _) => do
          return ((← said.get).splitOn ask.says).length == 2 && !(← hasEnded child.pid)
    finally
      release
  (running.zip waited).mapM fun ((ask, child, said, err, out), waited) => do
      let args := " ".intercalate ask.args.toList
      let code ← awaitProcess child s!"linger {args} to end"
      if code.isNone then
        return { args, waited, code, out := "", err := ← said.get }
      discard <| IO.wait err
      return { args, waited, code, out := ← IO.ofExcept (← IO.wait out), err := ← said.get }

def shellQuote (s : String) : String :=
  String.ofList
    (['\''] ++ s.toList.flatMap (fun c => if c == '\'' then ['\'', '\\', '\'', '\''] else [c]) ++
      ['\''])

def whileExists (file : String) : String := s!"while [ -e {file} ]; do sleep 0.05; done"

def untilExists (dir file : String) : String :=
  s!"while [ -d {dir} ] && [ ! -e {file} ]; do sleep 0.05; done"

def floodRun : Nat := 108894

def stallRuns (kept : Nat) : Nat := 2 * kept / floodRun + 1

def flooding (file : String → String) (mark reads : String) : String :=
  s!"stty raw -echo; : > {file "ready"}; ({whileExists (file "hold")}; i=0; \
     while [ -e {file "flood"} ] && seq 1 20000; do i=$((i+1)); \
     echo $i > {file "runs"}.tmp && mv {file "runs"}.tmp {file "runs"}; done; \
     printf '\\r\\n{mark}\\r\\n'; : > {file "over"}) & {reads}"

def holdFlood (file : String → String) : IO Unit := do
  for kind in ["hold", "flood"] do
    IO.FS.writeFile (file kind) ""

def floodRuns (file : String → String) : IO Nat := do
  let .ok said ← (IO.FS.readFile (file "runs")).toBaseIO | return 0
  return said.trimAscii.toString.toNat?.getD 0

def endFlood (file : String → String) : IO Unit := do
  for kind in ["hold", "flood"] do
    discard <| (IO.FS.removeFile (file kind)).toBaseIO

def pasted (text : String) : String := s!"\x1b[200~{text}\x1b[201~"

def keptText (kept : String) : IO String := do
  let .ok bytes ← (IO.FS.readBinFile kept).toBaseIO | return ""
  return (String.fromUTF8? bytes).getD s!"{bytes.size} bytes that are no text"

def awaitKept (kept text : String) : IO Bool :=
  await s!"{kept} to hold exactly {text.quote}" (return (← keptText kept) == text)

def Env.resumeKeeping (e : Env) (name : String) (waits : Bool := false) : IO (UInt32 × String) := do
  let shell := s!"{e.dir}/keeps.sh"
  let kept := s!"{e.dir}/keeps.{name}"
  unless ← System.FilePath.pathExists shell do
    writeProgram shell
        s!"#!/bin/sh\nstty raw -echo\n{whileExists "\"$KEEPS.gate\""}\n\
          printf 'up$ \\033[?2004h'\nexec tee \"$KEEPS\"\n"
        0o700
  if waits then
    IO.FS.writeFile s!"{kept}.gate" ""
  let (rc, _, _) ← e.cliEnv #[("SHELL", some shell), ("KEEPS", some kept)] #["resume", name]
  return (rc, kept)

def hexValue? (s : String) : Option Nat :=
  s.foldl
    (fun acc c =>
      acc.bind fun n =>
        if c.isDigit then some (16 * n + (c.toNat - '0'.toNat))
        else if 'a' ≤ c && c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10)) else none)
    (if s.isEmpty then none else some 0)

def withoutPendin (settings : String) : String :=
  String.intercalate ":" <|
    (settings.splitOn ":").map fun field =>
      match (field.dropPrefix? "lflag=").bind (fun hex => hexValue? hex.toString) with
      | some flags =>
        "lflag=" ++
          String.ofList (Nat.toDigits 16 (if flags.testBit 29 then flags - 0x20000000 else flags))
      | none => field

def readText (path : System.FilePath) : IO String := do
  if ← path.pathExists then
    IO.FS.readFile path
  else
    pure ""

def lines (s : String) : List String :=
  let l := s.splitOn "\n"
  if l.getLast? == some "" then l.dropLast else l

def Env.dirNames (e : Env) (ext : String) : IO (List String) := do
  let entries ← System.FilePath.readDir (System.FilePath.mk e.dir)
  let names :=
    entries.toList.filterMap fun de => if de.fileName.endsWith ext then some de.fileName else none
  return names.toArray.qsort (· < ·) |>.toList

def Env.log (e : Env) (name : String) : IO String := do
  try
    IO.FS.readFile s!"{e.dir}/logs/{name}.log"
  catch _ =>
    pure ""

def Env.awaitLog (e : Env) (name line : String) : IO Bool :=
  await s!"the log of {name} to say {line.quote}" (return has (← e.log name) line)

def tabRecords (txt : String) : List (String × String) :=
  txt.splitOn "\n" |>.filterMap fun line =>
    match line.splitOn "\t" with
    | [k, v] => some (k, v)
    | _ => none

def readCanonical (bytes : ByteArray) : Except ExactJSON.ReadError ExactJSON.Value :=
  match (ExactJSON.Value.reader Linger.Display.Listing.depth).run bytes with
  | .ok value =>
    if (ExactJSON.Value.render value).toUTF8.data == bytes.data then .ok value
    else .error ⟨0, "not the canonical text of the value it reads"⟩
  | .error e => .error e

def listingRecords (txt : String) : List (List (String × String)) :=
  ((txt.splitOn "\n").filter (!·.isEmpty)).filterMap fun line => do
    let value ← (readCanonical line.toUTF8).toOption
    let record : Linger.Display.Listing.Record ← (ExactJSON.fromValue? value).toOption
    pure record.fields

def records (txt : String) : List (String × String) := (listingRecords txt).flatten

private def misreadsKept : Nat := 4

private def misread (key note : String) : IO Unit :=
  bear fun bears =>
    { bears with misreads := ((key, note) :: bears.misreads.filter (·.1 != key)).take misreadsKept }

def rowName (row : String) : String := ((String.ofList (row.toList.drop 4)).splitOn " ").headD ""

def notAnswered (record : List (String × String)) : Bool :=
  record.lookup "state" == some "live" && (Linger.Display.Listing.statusOf record).state == .unknown

def rowNotAnswered (row : String) : Bool :=
  (row.toList.drop 2).head? == some (Linger.Display.Status.icon .unknown)

def recordsLate (names : List String) (out : String) : Bool :=
  (listingRecords out).any fun record =>
    (names.isEmpty || names.any (record.lookup "name" == some ·)) && notAnswered record

def rowsLate (names : List String) (out : String) : Bool :=
  (lines out).any fun row => (names.isEmpty || names.contains (rowName row)) && rowNotAnswered row

private def daemonsOf (names : List String) : String :=
  if names.isEmpty then "the daemon of each session listed"
  else s!"the daemon{if names.length == 1 then "" else "s"} of {", ".intercalate names}"

def readThrough {α : Type} (names : List String) (listing : IO α) (late : α → Bool)
    (onLate : IO Unit := pure ()) : IO (α × Nat) := do
  beginWait
  let last ← IO.mkRef (← listing)
  let count ← IO.mkRef 0
  let look : IO Bool := do
    unless late (← last.get) do
      return true
    count.modify (· + 1)
    onLate
    last.set (← listing)
    return false
  let _ ← waitFor hangMs look
  let got ← last.get
  let answered := !late got
  let n := (← count.get) + if answered then 0 else 1
  let plural := if n == 1 then "" else "s"
  if !answered then
    hung s!"a listing in which {daemonsOf names} answered, after {n} that came back unanswered"
  else if n > 0 then
    printLine s!"unanswered: {n} listing{plural} came back before {daemonsOf names} answered"
  return (got, n)

structure Reading where
  code : UInt32
  out : String
  err : String
  record : Option (List (String × String))
  unanswered : Nat

private def oneLine (text : String) : String := "\\n".intercalate (lines text)

def Reading.why (r : Reading) (name : String) : String :=
  let record :=
    match r.record with
    | none => s!"no record names {name}"
    | some fields =>
      let shown (key : String) := (fields.lookup key).getD "(none)"
      s!"its record reads state {shown "state"}, status {shown "status"}, attention \
        {shown "attention"}"
  let plural := if r.unanswered == 1 then "" else "s"
  let late :=
    if r.unanswered == 0 then ""
    else s!", after {r.unanswered} listing{plural} its daemon did not answer"
  s!"{record}{late}; the listing exited {r.code}, stdout: {oneLine r.out}, stderr: \
    {oneLine r.err}"

def Env.reading (e : Env) (name : String) (args : Array String)
    (extra : Array (String × Option String) := #[]) (onLate : IO Unit := pure ()) : IO Reading := do
  let ((code, out, err), unanswered) ←
    readThrough [name] (e.cliEnv extra args) (fun (_, out, _) => recordsLate [name] out) onLate
  let record := (listingRecords out).find? (·.lookup "name" == some name)
  return { code, out, err, record, unanswered }

def Env.rows (e : Env) (names : List String) (args : Array String := #["ls"]) : IO (List String) :=
  (lines ·.1) <$> readThrough names (e.out args) (rowsLate names)

def Reading.field (r : Reading) (name field : String) : IO (Option String) := do
  let value := r.record.bind (·.lookup field)
  if value.isNone then
    misread s!"{name} {field}" s!"{name} has no {field}: {r.why name}"
  return value

def Env.info (e : Env) (name field : String) (extra : Array (String × Option String) := #[]) :
    IO (Option String) := do
  (← e.reading name #["ls", "--porcelain", "--", name] extra).field name field

def Env.field (e : Env) (name field : String) : IO (Option String) := do
  (← e.reading name #["ls", "--porcelain"]).field name field

def Env.awaitClients (e : Env) (name : String) (n : Nat) : IO Bool :=
  await s!"{name} to count {n} client{if n == 1 then "" else "s"}"
    (return (← e.info name "clients") == some (toString n))

def Env.awaitFirstSave (e : Env) (name : String) : IO Bool :=
  await s!"the first save of {name} to land" (return (← e.info name "lastsave").isSome)

def Env.awaitCapture (e : Env) (name marker : String) : IO Bool :=
  await s!"a capture of {name} to show {marker}"
    (return has (← e.out #["capture", "--history", name]) marker)

def awaitPath (path : System.FilePath) : IO Bool :=
  await s!"{path} to exist" (System.FilePath.pathExists path)

def Env.row (e : Env) (name : String) : IO (List (String × String)) := do
  let r ← e.reading name #["ls", "--porcelain"]
  if r.record.all notAnswered then
    misread s!"{name} status" s!"{name}'s status: {r.why name}"
  return (r.record.getD []).filter (·.1 != "name")

def Env.status (e : Env) (name : String) : IO Linger.Display.Status.Status := do
  return Linger.Display.Listing.statusOf (← e.row name)

def Env.state (e : Env) (name : String) : IO Linger.Display.Status.State := do
  return (← e.status name).state

def Env.attention (e : Env) (name : String) : IO Linger.Display.Status.Attention := do
  return (← e.status name).attention

def Env.owns (e : Env) (pid : UInt32) : IO Bool := ownIn [e.dir, e.home] pid

def Env.signalOwn (e : Env) (pid sig : UInt32) : IO Bool := do
  return (← withPin pid (e.owns pid) (·.signal sig)).getD false

def signalEnds (held : Pin) (sig : UInt32) (what : String) : IO Bool := do
  unless ← held.signal sig do
    return false
  await what (return !(← held.alive) || (← hasEnded held.pid))

def Env.program (e : Env) (name : String) (extra : Array (String × Option String) := #[]) :
    IO (Option Pin) := do
  let some program := (← e.info name "pid" extra).bind (·.toNat?) | return none
  if program == 0 || program > 0x7FFFFFFF then
    return none
  pin program.toUInt32 (e.owns program.toUInt32)

def Env.holder (e : Env) (name : String) (extra : Array (String × Option String) := #[]) :
    IO (Option Pin) := do
  let some held ← e.program name extra | return none
  try
    let some { parent, .. } ← procOf held.pid | return none
    unless 1 < parent && parent ≤ 0x7FFFFFFF && (← held.alive) do
      return none
    pin parent.toUInt32 (e.owns parent.toUInt32)
  finally
    held.close

def workerOf (holder : UInt32) : IO (Option UInt32) := do
  let works (child : UInt32) : IO Bool := do
    return ((← (cmdlineOf child).toBaseIO).toOption.getD []).contains "__work"
  let named : IO (Option UInt32) := do
    for thread in ← System.FilePath.readDir s!"/proc/{holder}/task" do
      let children ← IO.FS.readFile (thread.path / "children")
      if let some worker←
          ((children.splitOn " ").filterMap (·.toNat?.map (·.toUInt32))).findM? works then
        return some worker
    return none
  if let .ok (some worker)← named.toBaseIO then
    return some worker
  let out ←
    IO.Process.output { cmd := "ps", args := #["-A", "-o", "pid=", "-o", "ppid=", "-o", "args="] }
  return (lines out.stdout).findSome? fun line =>
      match (line.splitOn " ").filter (· != "") with
      | pid :: parent :: words =>
        if parent == toString holder && words.contains "__work" then pid.toNat?.map (·.toUInt32)
        else none
      | _ => none

structure Served where
  holder : Pin
  worker : Option Pin

def Served.pids (s : Served) : List UInt32 := s.holder.pid :: (s.worker.map (·.pid)).toList

def Served.close (s : Served) : IO Unit := do
  if let some worker := s.worker then
    worker.close
  s.holder.close

def Env.served (e : Env) (name : String) (extra : Array (String × Option String) := #[]) :
    IO (Option Served) := do
  let some holder ← e.holder name extra | return none
  let found : IO (Option Served) := do
    let some pid ← workerOf holder.pid | return some { holder, worker := none }
    unless ← holder.alive do
      return none
    return (← pin pid (e.owns pid)).map fun worker => { holder, worker := some worker }
  match ← found.toBaseIO with
  | .ok (some served) =>
    return some served
  | .ok none =>
    holder.close
    return none
  | .error err =>
    holder.close
    throw err

def Env.line (e : Env) (name : String) : IO UInt32 := do
  connectedOr s!"a line to '{name}'" (← unixConnect s!"{e.dir}/{name}.keys")

def Env.holderPid (e : Env) (name : String) : IO (Option UInt32) := do
  let some holder ← e.holder name | return none
  holder.close
  return some holder.pid

def Env.daemon (e : Env) (name : String) (extra : Array (String × Option String) := #[]) :
    IO (Option Pin) := do
  let some served ← e.served name extra | return none
  let some worker := served.worker | return some served.holder
  served.holder.close
  return some worker

def Env.withDaemon {α : Type} (e : Env) (name : String) (f : Pin → IO α) : IO (Option α) := do
  let some held ← e.daemon name | return none
  try
    return some (← f held)
  finally
    held.close

def Env.daemonPid (e : Env) (name : String) : IO (Option UInt32) := e.withDaemon name (return ·.pid)

private def flockHolders (table : String) : List Nat :=
  ((table.splitOn "\n").filterMap fun line =>
      match ((line.splitOn " ").filter (· != "")).dropWhile (· != "FLOCK") with
      | _ :: _ :: _ :: pid :: _ => pid.toNat?
      | _ => none).eraseDups

private def argsOf (bytes : ByteArray) : List String :=
  let args := bytes.toList.splitOn 0
  (if args.getLast? == some [] then args.dropLast else args).map fun arg =>
    (String.fromUTF8? (ByteArray.mk arg.toArray)).getD ""

private def daemonCandidates : IO (List (UInt32 × List String)) := do
  if ← Os.Shell.procfs then
    if let .ok table← (IO.FS.readFile "/proc/locks").toBaseIO then
      let mut found := []
      for pid in flockHolders table do
        if let .ok bytes← (IO.FS.readBinFile s!"/proc/{pid}/cmdline").toBaseIO then
          found := (pid.toUInt32, argsOf bytes) :: found
      return found
  let listed ←
    IO.Process.output { cmd := "ps", args := #["-ww", "-A", "-o", "pid=", "-o", "args="] }
  return (listed.stdout.splitOn "\n").filterMap fun line =>
      match (line.splitOn " ").filter (· != "") with
      | pid :: args => pid.toNat?.map fun pid => (pid.toUInt32, args)
      | [] => none

def begunDaemon (what : String) (wanted : List String → Bool) : IO (Option UInt32) := do
  let found ← IO.mkRef (none : Option UInt32)
  discard <|
      await what do
        let candidates ← daemonCandidates
        match candidates.find? fun (_, args) => args[1]? == some "__handed" && wanted args with
        | some (pid, _) =>
          found.set (some pid)
          return true
        | none =>
          return false
  found.get

def requestDaemon (a : Env) (verb name : String) : IO (Option UInt32) :=
  begunDaemon s!"the daemon of {verb} {name} to run" fun args =>
    args.contains verb && args.any (·.startsWith s!"{a.dir}/logs/{name}.start-")

def Env.withBegun {α : Type} (e : Env) (verb name : String) (f : Pin → IO α) : IO (Option α) := do
  let some pid ← requestDaemon e verb name | return none
  let some held ← pin pid (e.owns pid) | return none
  try
    return some (← f held)
  finally
    held.close

def Env.letGo (e : Env) (id : String) : IO Bool :=
  await s!"the holder of {id} to let its socket and its locks go" do
    return !(← System.FilePath.pathExists s!"{e.dir}/{id}.sock") &&
        !(← lockHeld s!"{e.dir}/{id}.lock") &&
        !(← lockHeld s!"{e.dir}/.locks/{id}.lock")

def Env.daemonRecord (e : Env) (name file : String) : IO String := do
  let some held ← e.daemon name | throw (IO.userError s!"no daemon answered for '{name}'")
  try
    let record ← IO.FS.readFile s!"/proc/{held.pid}/{file}"
    unless ← held.alive do
      throw (IO.userError s!"the daemon of '{name}' ended while its {file} was read")
    return record
  finally
    held.close

def Env.whileDaemonStopped {α : Type} (e : Env) (name : String) (ms : Nat) (action : IO α) :
    IO (Option (Hold α)) := e.withDaemon name (whileStopped · ms action)

def Env.daemonPeakKb (e : Env) (name : String) : IO (Option Nat) := do
  unless ← System.FilePath.pathExists "/proc/self/status" do
    return none
  let status ← e.daemonRecord name "status"
  let peak :=
    (lines status).findSome? fun line =>
      (line.dropPrefix? "VmHWM:").bind fun rest =>
        ((rest.toString.split Char.isWhitespace).toStringList.filter (· != "")).head?.bind
          String.toNat?
  match peak with
  | some kb =>
    return some kb
  | none =>
    throw (IO.userError s!"no VmHWM line for the daemon of '{name}'")

def Env.daemonWrites (e : Env) (name : String) : IO (Option Nat) := do
  unless ← System.FilePath.pathExists "/proc/self/io" do
    return none
  let io ← e.daemonRecord name "io"
  match
    (lines io).findSome? fun line =>
      (line.dropPrefix? "syscw:").bind (·.toString.trimAscii.toString.toNat?) with
  | some n =>
    return some n
  | none =>
    throw (IO.userError s!"no syscw line for the daemon of '{name}'")

def hugePagesUnshown : IO (Option String) := do
  unless ← System.FilePath.pathExists "/proc/self/status" do
    return some "no /proc"
  unless ← System.FilePath.isDir "/sys/kernel/mm/transparent_hugepage" do
    return some "no transparent huge pages"
  return none

def procField (record key : String) : Option String :=
  (lines record).findSome? fun line =>
    (line.dropPrefix? s!"{key}:").map (·.toString.trimAscii.toString)

def hugePagesSaid (unshown : Option String) (read : String) : String :=
  match unshown with
  | some why => s!"skipped: {why}"
  | none => read

private def statOf (stat : String) : List String :=
  (((stat.splitOn ")").getLastD "").splitOn " ").filter (· != "")

private def statFields (pid : UInt32) : IO (List String) := do
  return statOf (← IO.FS.readFile s!"/proc/{pid}/stat")

def processUsage (pid : UInt32) : IO (Option (Nat × Nat × Nat)) := do
  unless ← System.FilePath.pathExists "/proc/self/stat" do
    return none
  let fields ← statFields pid
  match fields[8]?.bind String.toNat?, ((fields.drop 11).take 4).mapM String.toNat? with
  | some cminflt, some [utime, stime, cutime, cstime] =>
    return some ((utime + stime) * 10, (cutime + cstime) * 10, cminflt)
  | _, _ =>
    throw (IO.userError s!"unreadable /proc/{pid}/stat")

def processUserMs (pid : UInt32) : IO (Option Nat) := do
  unless ← System.FilePath.pathExists "/proc/self/stat" do
    return none
  match (← statFields pid)[11]?.bind String.toNat? with
  | some utime =>
    return some (utime * 10)
  | none =>
    throw (IO.userError s!"unreadable /proc/{pid}/stat")

def Env.daemonThreadsUserMs (e : Env) (name : String) : IO (Option (List (String × Nat))) := do
  unless ← System.FilePath.pathExists "/proc/self/stat" do
    return none
  let some held ← e.daemon name | throw (IO.userError s!"no daemon answered for '{name}'")
  try
    let mut threads := []
    for t in ← System.FilePath.readDir s!"/proc/{held.pid}/task" do
      try
        let stat ← IO.FS.readFile s!"/proc/{held.pid}/task/{t.fileName}/stat"
        if let some utime := (statOf stat)[11]?.bind String.toNat? then
          threads := threads ++ [(t.fileName, utime * 10)]
      catch _ =>
        pure ()
    unless ← held.alive do
      throw (IO.userError s!"the daemon of '{name}' ended while its threads were read")
    return some threads
  finally
    held.close

def Served.crash (s : Served) (name : String) : IO Bool := do
  if let some worker := s.worker then
    discard <| worker.signal sigstop
  let ended ← signalEnds s.holder sigkill s!"the holder of '{name}', killed, to be gone"
  let some worker := s.worker | return ended
  return (← signalEnds worker sigkill s!"the worker of '{name}', killed, to be gone") && ended

def Env.crashDaemon (e : Env) (name : String) : IO Bool := do
  let some served ← e.served name | return false
  try
    served.crash name
  finally
    served.close

structure Beside where
  child :
    IO.Process.Child { stdin := .null, stdout := .null, stderr := .piped : IO.Process.StdioConfig }
  said : IO.Ref String
  code : IO.Ref (Option UInt32)
  reader : Task (Except IO.Error Unit)

private def besideOf
    (child :
      IO.Process.Child
        { stdin := .null, stdout := .null, stderr := .piped : IO.Process.StdioConfig }) :
    IO Beside := do
  let said ← IO.mkRef ""
  let reader ←
    IO.asTask
        (do
          repeat
            let line ← child.stderr.getLine
            if line.isEmpty then
              break
            said.modify (· ++ line))
        Task.Priority.dedicated
  return { child, said, code := ← IO.mkRef none, reader }

def Env.beside (e : Env) (args : Array String) (extra : Array (String × Option String) := #[]) :
    IO Beside := do
  besideOf
      (←
        launch
            (spawnGuarded
              { cmd := e.bin, args, cwd := some e.home, env := e.procEnv ++ extra, stdin := .null,
                stdout := .null, stderr := .piped }))

def Env.sending (e : Env) (name : String) : IO (IO.FS.Handle × Beside) := do
  let child ←
    launch
        (spawnGuarded
          { cmd := e.bin, args := #["send", name, "-"], cwd := some e.home, env := e.procEnv,
            stdin := .piped, stdout := .null, stderr := .piped })
  let (input, child) ← child.takeStdin
  return (input, ← besideOf child)

def sendAnswer (name : String) (total : Nat) (heard : Linger.App.Send.Heard) : UInt32 × String :=
  (Linger.App.cli.code (Linger.App.cli.answer (Linger.App.client.send total heard)),
    String.join
      ((Linger.App.client.sendSays name total heard).map fun text =>
        Linger.App.cli.render { text }))

def Beside.ended (b : Beside) : IO Bool := do
  if (← b.code.get).isNone then
    b.code.set (← b.child.tryWait)
  return (← b.code.get).isSome

def Beside.says (b : Beside) (text : String) : IO Bool := do
  discard <|
      await s!"a command beside its check to say {text.quote} or to end"
        (return has (← b.said.get) text || (← b.ended))
  return has (← b.said.get) text

def Beside.finish (b : Beside) (what : String) : IO (Option UInt32 × String) := do
  if (← b.code.get).isNone then
    b.code.set (← awaitProcess b.child what)
  if (← b.code.get).isSome then
    discard <| IO.wait b.reader
  return (← b.code.get, ← b.said.get)

def killWaits (name : String) : String := (Linger.App.client.killSays name .asked).getD ""

structure Forced where
  first : Option UInt32
  waited : Bool
  second : Option UInt32
  ms : Nat

def Env.endByForce (e : Env) (name : String) (extra : Array (String × Option String) := #[]) :
    IO Forced := do
  let kill ← e.beside #["kill", "--", name] extra
  let waited ← kill.says (killWaits name)
  let began ← monotonicMs
  let second ←
    if ← kill.ended then
      pure none
    else
      some <$> (·.1) <$> e.cliEnv extra #["kill", "--", name]
  let ms := (← monotonicMs) - began
  let (first, _) ← kill.finish s!"the kill of {name} to end"
  return { first, waited, second, ms }

def Env.killAll (e : Env) (names : Array String) : IO Unit := do
  for n in names do
    discard <| e.endByForce n

def entriesBelow (dir : System.FilePath) : IO (Array (System.FilePath × IO.FS.FileType)) := do
  let mut pending := #[dir]
  let mut found := #[]
  repeat
    let some next := pending.back? | break
    pending := pending.pop
    let entries ←
      try
        next.readDir
      catch _ =>
        pure #[]
    for entry in entries do
      if let .ok metadata← entry.path.symlinkMetadata.toBaseIO then
        found := found.push (entry.path, metadata.type)
        if metadata.type == .dir then
          pending := pending.push entry.path
  return found

def printLogs (dir : System.FilePath) (keep : Nat := 20) : IO Unit := do
  let logs :=
    (← entriesBelow dir).filter fun (path, type) =>
      type == .file && path.extension == some "log" && path.parent.bind (·.fileName) == some "logs"
  for (path, _) in logs.qsort (·.1.toString < ·.1.toString) do
    let text ←
      try
        IO.FS.readFile path
      catch _ =>
        pure ""
    let shown := lines text
    for line in shown.drop (shown.length - keep) do
      IO.println s!"  log {path}: {line}"

def heldLocks (dir : System.FilePath) : IO (List System.FilePath) := do
  let mut held := []
  for (path, type) in ← entriesBelow dir do
    if type == .file && path.extension == some "lock" then
      unless ← lockFree path.toString do
        held := path :: held
  return held.reverse

def Env.endSessions (e : Env) : IO Unit := do
  for (socket, _) in (← entriesBelow (System.FilePath.mk e.dir)).filter (·.2 == .other) do
    let some id := (socket.fileName.bind (·.dropSuffix? ".sock")).map (·.toString) | continue
    let dir := (socket.parent.getD (System.FilePath.mk e.dir)).toString
    let entries ←
      try
        (← System.FilePath.readDir s!"{dir}/names").toList.filterMapM fun entry => do
            if entry.fileName.startsWith "." then
              return none
            return some ((← IO.FS.readFile entry.path).trimAscii.toString, entry.fileName)
      catch _ =>
        pure []
    try
      discard <| e.endByForce ((entries.lookup id).getD id) #[("LINGER_DIR", some dir)]
    catch _ =>
      pure ()
  discard <|
      await s!"every process of {e.dir} to let its locks go"
        (return (← heldLocks (System.FilePath.mk e.dir)).isEmpty)

def Env.retire (e : Env) (red : Bool) : IO Unit := do
  if (← IO.getEnv "LINGER_TEST_DIR").isSome then
    return
  e.endSessions
  if red then
    printLogs (System.FilePath.mk e.dir)
  try
    IO.FS.removeDirAll (System.FilePath.mk e.dir)
  catch err =>
    IO.eprintln s!"could not remove {e.dir}: {err}"

def verdict (e : Env) : IO UInt32 := do
  let code ← finish
  e.retire (code != 0)
  return code

def Env.suite (slug : String) (body : Env → IO Unit) : IO UInt32 := do
  let e ← Env.make slug
  try
    body e
  catch err =>
    e.retire true
    throw err
  verdict e

inductive Json where
  | null
  | bool (value : Bool)
  | int (value : Int)
  | str (value : String)
  | arr (items : List Json)
  | obj (members : List (String × Json))
  deriving Inhabited

mutual
def Json.value : Json → ExactJSON.Value
  | .null => .null
  | .bool value => .boolean value
  | .int value => .integer value
  | .str value => .string value
  | .arr items => .array (Json.values items).toArray
  | .obj members => .tableOf (Json.memberValues members)
def Json.values : List Json → List ExactJSON.Value
  | [] => []
  | item :: rest => item.value :: Json.values rest
def Json.memberValues : List (String × Json) → List (String × ExactJSON.Value)
  | [] => []
  | (key, item) :: rest => (key, item.value) :: Json.memberValues rest
end

mutual
def Json.ofValue : ExactJSON.Value → Json
  | .null => .null
  | .boolean value => .bool value
  | .integer value => .int value
  | .decimal _ => .null
  | .string value => .str value
  | .array ⟨items⟩ => .arr (Json.ofValues items)
  | .table members => .obj (Json.ofMembers members)
def Json.ofValues : List ExactJSON.Value → List Json
  | [] => []
  | item :: rest => Json.ofValue item :: Json.ofValues rest
def Json.ofMembers {lo : Option String} : ExactJSON.Members lo → List (String × Json)
  | .nil => []
  | .cons key _ item rest => (key, Json.ofValue item) :: Json.ofMembers rest
end

def Json.render (value : Json) : String := ExactJSON.Value.render value.value

def Json.parse (text : String) : Except String Json :=
  match readCanonical text.toUTF8 with
  | .ok value => .ok (Json.ofValue value)
  | .error e => .error e.text

def Json.member? (key : String) : Json → Option Json
  | .obj members => members.lookup key
  | _ => none

def Json.text? : Json → Option String
  | .str value => some value
  | _ => none

end Verify.Harness
