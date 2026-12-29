module

import all Os.WorldSpec
public import Os.CoreSpec
import Os.CoreCode.Wait
import Os.CoreCode.Write
import Os.CoreCode.Lock
import Os.CoreCode.Listen
public import Os.CoreCode.Tool
public import Os.CoreCode.Lack
public import Std.Async.Signal
import Std.Async.System

public section

namespace Os.Shell

def POLLIN : UInt32 := 0x001

def POLLOUT : UInt32 := 0x004

def POLLERR : UInt32 := 0x008

def POLLHUP : UInt32 := 0x010

def POLLNVAL : UInt32 := 0x020

private def checkCString (what : String) (value : String) : IO Unit := do
  if value.contains '\x00' then
    throw (IO.userError s!"{what}: NUL cannot be represented in a POSIX string")

private def checkCommand (what prog : String) (args : Array String) : IO Unit := do
  checkCString s!"{what} program" prog
  for arg in args do
    checkCString s!"{what} argument" arg

private def checkWinsize (cols rows : UInt32) : IO Unit := do
  if cols > 0xFFFF || rows > 0xFFFF then
    throw (IO.userError "winsize: columns and rows must fit unsigned 16-bit fields")

def ignoreSighup : IO Unit := Boundary.ignoreSighup

def disableThp : IO Unit := discard Boundary.disableThp

def noCore : IO Unit := Boundary.noCore

def close (fd : UInt32) : IO Unit := Boundary.close fd

def setNonblock (fd : UInt32) : IO Unit := Boundary.setNonblock fd

def ttyOpenAgain (fd : UInt32) : IO (Option UInt32) := do
  let again ← Boundary.ttyOpenAgain fd
  return if again < 0 then none else some again.toUInt64.toUInt32

def read (fd : UInt32) (max : USize) : IO (Option ByteArray) := do
  if max == 0 then
    throw (IO.userError "read: max must be positive (0 cannot distinguish EOF)")
  Boundary.read fd max

def closedFd : UInt32 := 0xFFFFFFFF

def poll (fds events : Array UInt32) (timeoutMs : Int32) : IO (Array UInt32) :=
  Boundary.poll fds events timeoutMs

def write (fd : UInt32) (bytes : ByteArray) (off : USize) : IO Os.Write.Result := do
  let n ← Boundary.write fd bytes off
  if n ≥ 0 then
    return .wrote n.toNatClampNeg
  if n == -1 then
    return .gone
  return .full

def writePiece (fd : UInt32) (bytes : ByteArray) (off max : Nat) : IO Os.Write.Result :=
  write fd (bytes.extract off (off + max)) 0

def writeAll (fd : UInt32) (bytes : ByteArray) : IO Unit := do
  let mut off : Nat := 0
  repeat
    match Os.Write.next bytes.size off (← write fd bytes (USize.ofNat off)) with
    | .write to =>
      off := to
    | .await =>
      let _ ← poll #[fd] #[POLLOUT] (-1)
    | .done =>
      return
    | .gone =>
      throw (IO.userError s!"write_all: peer gone (fd {fd})")

inductive SpawnFailure where
  | directory (why : String)
  | notFound (why : String)
  | notRunnable (why : String)
  | tooBig (why : String)
  deriving Repr, DecidableEq

def SpawnFailure.why : SpawnFailure → String
  | .directory why | .notFound why | .notRunnable why | .tooBig why => why

private def failureWords : SpawnFailure → String
  | .directory why => s!"spawn_pty: chdir: {why}"
  | .notFound why | .notRunnable why | .tooBig why => s!"spawn_pty: execve: {why}"

structure SpawnReset where
  dispositions : Bool := true
  mask : Bool := true
  descriptors : Bool := true
  hugePages : Bool := true
  deriving Repr, DecidableEq

def trySpawnPty (cols rows : UInt32) (cwd prog : String) (args : Array String) (reset : SpawnReset)
    (env : Option (Array ByteArray) := none) : IO (Except SpawnFailure (UInt32 × UInt32)) := do
  checkWinsize cols rows
  checkCString "spawnPty cwd" cwd
  checkCommand "spawnPty" prog args
  if let some entries := env then
    for entry in entries do
      if entry.data.contains 0 then
        throw (IO.userError "spawnPty: an environment entry holds a NUL")
  let spawned ←
    Boundary.spawnPty cols rows cwd prog args env.isSome (env.getD #[]) reset.dispositions
        reset.mask reset.descriptors reset.hugePages
  match spawned with
  | .ok packed =>
    return .ok ((packed >>> 32).toUInt32, packed.toUInt32)
  | .error (1, why) =>
    return .error (.directory why)
  | .error (2, why) =>
    return .error (.notFound why)
  | .error (4, why) =>
    return .error (.tooBig why)
  | .error (_, why) =>
    return .error (.notRunnable why)

def spawnPty (cols rows : UInt32) (cwd prog : String) (args : Array String)
    (reset : SpawnReset := {}) (env : Option (Array ByteArray) := none) : IO (UInt32 × UInt32) := do
  match ← trySpawnPty cols rows cwd prog args reset env with
  | .ok started =>
    return started
  | .error failure =>
    throw (IO.userError (failureWords failure))

structure Piped where
  pid : UInt32
  input : UInt32
  output : UInt32
  errors : UInt32
  deriving Repr, DecidableEq

def trySpawnPiped (prog : String) (args : Array String) (isolated : Bool) :
    IO (Except SpawnFailure Piped) := do
  checkCommand "spawnPiped" prog args
  match ← Boundary.spawnPiped prog args isolated true with
  | .ok (first, second) =>
    return .ok
        { pid := (first >>> 32).toUInt32, input := first.toUInt32,
          output := (second >>> 32).toUInt32, errors := second.toUInt32 }
  | .error (2, why) =>
    return .error (.notFound why)
  | .error (4, why) =>
    return .error (.tooBig why)
  | .error (_, why) =>
    return .error (.notRunnable why)

def ptyPeer (master : UInt32) : IO UInt32 := Boundary.ptyPeer master

def winsizeGet (fd : UInt32) : IO (UInt32 × UInt32) := do
  let packed ← Boundary.winsizeGet fd
  return ((packed >>> 32).toUInt32, packed.toUInt32)

def winsizeSet (fd cols rows : UInt32) : IO Unit := do
  checkWinsize cols rows
  Boundary.winsizeSet fd cols rows

def unixListen (path : String) : IO UInt32 := do
  checkCString "unixListen path" path
  Boundary.unixListen path

def holdThen {α : Type} (fd : UInt32) (setup : IO α) : IO α := do
  try
    setup
  catch err =>
    close fd
    throw err

def listenThen {α : Type} (path : String) (setup : UInt32 → IO α) : IO (UInt32 × α) := do
  let fd ← unixListen path
  return (fd, ← holdThen fd (setup fd))

def dgramBind (path : String) : IO UInt32 := do
  checkCString "dgramBind path" path
  Boundary.dgramBind path

def dgramSend (path : String) (bytes : ByteArray) : IO Bool := do
  checkCString "dgramSend path" path
  return (← Boundary.dgramSend path bytes) == bytes.size.toInt64

def unixConnect (path : String) (nonblocking : Bool := false) :
    IO (Except Os.Connect.Failure UInt32) := do
  checkCString "unixConnect path" path
  return match ← Boundary.unixConnect path nonblocking with
    | .ok fd => .ok fd
    | .error 0 => .error .busy
    | .error 1 => .error .refused
    | .error 2 => .error .missing
    | .error _ => .error .failed

def socketPair : IO (UInt32 × UInt32) := do
  let packed ← Boundary.socketPair
  return (packed.toUInt32, (packed >>> 32).toUInt32)

def shutWrite (fd : UInt32) : IO Unit := Boundary.shutWrite fd

def accept (fd : UInt32) : IO Int64 := Boundary.accept fd

def peerPid (fd : UInt32) : IO (Option UInt32) := do
  match ← (Boundary.peerPid fd).toBaseIO with
  | .ok pid =>
    return if 0 < pid && pid ≤ 0x7FFFFFFF then some pid else none
  | .error _ =>
    return none

def namesHeld (fd : UInt32) (path : String) : IO Bool := do
  checkCString "namesHeld path" path
  Boundary.namesHeld fd path

def flock (mode : UInt32) (path : String) : IO Int64 := do
  checkCString "flock path" path
  for attempt in [0:Os.Lock.attempts] do
    let fd ← Boundary.flock path mode
    if fd < 0 then
      return fd
    let held := fd.toUInt64.toUInt32
    let named ←
      try
        namesHeld held path
      catch error =>
        Boundary.close held
        throw error
    match Os.Lock.next attempt named with
    | .hold =>
      return fd
    | .again =>
      Boundary.close held
    | .busy =>
      Boundary.close held
      return -1
  return -1

def unlinkHeld (fd : UInt32) (path : String) : IO Unit := do
  if ← namesHeld fd path then
    IO.FS.removeFile path

def lockHeld (path : String) : IO Bool := do
  checkCString "lockHeld path" path
  let handle ←
    try
      IO.FS.Handle.mk path .read
    catch
    | .noFileOrDirectory .. =>
      return false
    | error =>
      throw error
  let shared ← handle.tryLock (exclusive := false)
  if shared then
    handle.unlock
  return !shared

def linkNew (src dst : String) : IO Bool := do
  checkCString "linkNew source" src
  checkCString "linkNew destination" dst
  match ← (IO.FS.hardLink src dst).toBaseIO with
  | .ok () =>
    return true
  | .error (.alreadyExists ..) =>
    return false
  | .error error =>
    throw error

def renameNew (src dst : String) : IO Bool := do
  checkCString "renameNew source" src
  checkCString "renameNew destination" dst
  Boundary.renameNew src dst

def setTimes (path : String) (seconds : Option Int64) : IO Bool := do
  checkCString "setTimes path" path
  Boundary.setTimes path seconds.isNone (seconds.getD 0)

def fsyncPath (path : String) (directory : Bool := false) : IO Bool := do
  checkCString "fsyncPath path" path
  Boundary.fsyncPath path directory

def writeFile (mode : UInt32) (path : String) (bytes : ByteArray) (fresh : Bool := false) :
    IO Unit := do
  checkCString "writeFile path" path
  let fd ← Boundary.openFile path mode fresh
  try
    writeAll fd bytes
  finally
    close fd

def makeDir (mode : UInt32) (path : String) : IO Bool := do
  checkCString "makeDir path" path
  Boundary.makeDir path mode

inductive DirFound where
  | missing
  | link
  | other
  | directory (fd owner mode : UInt32)
  deriving Repr, DecidableEq

def openDir (path : String) (follow : Bool) : IO DirFound := do
  checkCString "openDir path" path
  match ← Boundary.openDir path follow with
  | .ok (fd, owner, mode) =>
    return .directory fd owner mode
  | .error (0, _) =>
    return .missing
  | .error (1, _) =>
    return .link
  | .error (2, _) =>
    return .other
  | .error (_, words) =>
    throw (IO.userError s!"openDir: {path}: {words}")

def fchmod (fd mode : UInt32) : IO Unit := Boundary.fchmod fd mode

def makeDirs (mode : UInt32) (path : String) : IO Unit := do
  checkCString "makeDirs path" path
  unless ← System.FilePath.isDir path do
    let mut above := if path.startsWith "/" then "/" else ""
    for part in path.splitOn "/" do
      if part.isEmpty then
        continue
      above := if above.isEmpty || above == "/" then above ++ part else above ++ "/" ++ part
      unless ← System.FilePath.isDir above do
        unless ← makeDir mode above do
          unless ← System.FilePath.isDir above do
            throw (IO.userError s!"makeDirs: {above} is not a directory")
  IO.Prim.setAccessRights path mode

def replaceFile (mode : UInt32) (path : String) (bytes : ByteArray) : IO Unit := do
  let tmp := path ++ ".tmp"
  writeFile mode tmp bytes
  let _ ← fsyncPath tmp
  IO.FS.rename tmp path
  let dir := ((System.FilePath.mk path).parent.map (·.toString)).getD ""
  let _ ← fsyncPath (if dir.isEmpty then "." else dir) (directory := true)

def placeFile (mode : UInt32) (path : String) (bytes : ByteArray) : IO Unit := do
  let tmp := path ++ ".tmp"
  writeFile mode tmp bytes
  let written ← (System.FilePath.metadata tmp).toBaseIO
  unless written.toOption.any (·.type == .file) do
    discard <| (IO.FS.removeFile tmp).toBaseIO
    throw (IO.userError s!"{path} was not replaced: {tmp} is not a regular file")
  IO.FS.rename tmp path

def replaceFresh (mode : UInt32) (path : String) (bytes : ByteArray) : IO Unit := do
  let tmp := s!"{path}.{← IO.Process.getPID}-{← IO.rand 0 0xFFFFFFFF}.new"
  writeFile mode tmp bytes (fresh := true)
  try
    discard <| fsyncPath tmp
    IO.FS.rename tmp path
  catch error =>
    discard <| (IO.FS.removeFile tmp).toBaseIO
    throw error
  let dir := ((System.FilePath.mk path).parent.map (·.toString)).getD ""
  discard <| fsyncPath (if dir.isEmpty then "." else dir) (directory := true)

def createFile (mode : UInt32) (path : String) (bytes : ByteArray)
    (sibling : Option String := none) : IO Bool := do
  let unique := s!"{path}.{← IO.Process.getPID}-{← IO.rand 0 0xFFFFFFFF}.new"
  let tmp := sibling.getD unique
  writeFile mode tmp bytes (fresh := sibling.isNone)
  try
    discard <| fsyncPath tmp
  catch error =>
    if sibling.isNone then
      discard <| (IO.FS.removeFile tmp).toBaseIO
    throw error
  let linked ←
    try
      match ← (IO.FS.hardLink tmp path).toBaseIO with
      | .ok () =>
        pure true
      | .error (.alreadyExists ..) =>
        pure false
      | .error error =>
        throw error
    finally
      match ← (IO.FS.removeFile tmp).toBaseIO with
      | .ok () | .error (.noFileOrDirectory ..) =>
        pure ()
      | .error error =>
        throw error
  if linked then
    let dir := ((System.FilePath.mk path).parent.map (·.toString)).getD ""
    let _ ← fsyncPath (if dir.isEmpty then "." else dir) (directory := true)
  return linked

private def failedWords (error : IO.Error) : String := ((toString error).splitOn "\n").headD ""

def readFound (path : String) : IO (Os.Found ByteArray) := do
  checkCString "readFound path" path
  match ← (IO.FS.readBinFile path).toBaseIO with
  | .ok bytes =>
    return .found bytes
  | .error (.noFileOrDirectory ..) =>
    return .missing
  | .error error =>
    return .failed (failedWords error)

def readHeadFound (path : String) (max : Nat) : IO (Os.Found ByteArray) := do
  checkCString "readHeadFound path" path
  let read : IO ByteArray := do
    let handle ← IO.FS.Handle.mk path .read
    let mut got := ByteArray.empty
    for _ in [0:max] do
      if max ≤ got.size then
        break
      let chunk ← handle.read (max - got.size).toUSize
      if chunk.isEmpty then
        break
      got := got ++ chunk.extract 0 (max - got.size)
    return got
  match ← read.toBaseIO with
  | .ok bytes =>
    return .found bytes
  | .error (.noFileOrDirectory ..) =>
    return .missing
  | .error error =>
    return .failed (failedWords error)

def lookFound (path : String) : IO (Os.Found Unit) := do
  checkCString "lookFound path" path
  match ← (System.FilePath.metadata path).toBaseIO with
  | .ok _ =>
    return .found ()
  | .error (.noFileOrDirectory ..) =>
    return .missing
  | .error error =>
    return .failed (failedWords error)

def listFound (path : String) : IO (Os.Found (List String)) := do
  checkCString "listFound path" path
  match ← Boundary.listDir path with
  | .ok names =>
    return .found names.toList
  | .error (0, _) =>
    return .missing
  | .error (_, words) =>
    return .failed words

def threadRoom : IO Bool := Boundary.threadRoom

private initialize refusals : IO.Ref (Array String) ←
  IO.mkRef #[]

def noThread (what : String) : BaseIO IO.Error := do
  let text := s!"{what}: no thread can start now"
  refusals.modify fun texts => if texts.contains text then texts else texts.push text
  return .userError text

def isNoThread : IO.Error → BaseIO Bool
  | .userError text => return (← refusals.get).contains text
  | _ => return false

def dedicated {α : Type} (what : String) (act : IO α) : IO (Task (Except IO.Error α)) := do
  unless ← threadRoom do
    throw (← noThread what)
  IO.asTask act Task.Priority.dedicated

private def detachScript : String :=
  "log=$1 mask=$2 hand=$3; shift 3; unset -f command echo test umask; case $1 in " ++
    "*/*) test -f \"$1\" && test -x \"$1\" ;; *) command -v \"$1\" >/dev/null 2>&1 ;; " ++
    "esac || exit 127; trap '' HUP INT QUIT; exec 3>&- 4>&- 5>&- 6>&- 7>&- 8>&- 9>&-; " ++
    "own=$(umask); umask \"$mask\"; " ++
    "{ { umask \"$own\"; exec \"$@\"; } </dev/null >>\"$log\" 2>&1 & } 3<&\"$hand\"; " ++
    "echo \"$!\""

private def holdingStdio {α : Type} (act : IO α) : IO α := do
  let mut held := #[]
  for _ in [0:2] do
    let (first, second) ← socketPair
    for fd in [first, second] do
      if fd < 3 then
        held := held.push fd
      else
        close fd
  try
    act
  finally
    for fd in held do
      close fd

private def readyLog (mode : UInt32) (path : String) : IO Unit := do
  unless ← System.FilePath.pathExists path do
    try
      writeFile mode path ByteArray.empty (fresh := true)
      return
    catch err =>
      unless ← System.FilePath.pathExists path do
        throw err
  if ← System.FilePath.isDir path then
    throw (IO.userError s!"spawnDetached: the log {path} is a directory")
  IO.Prim.setAccessRights path mode

def spawnDetached (logMode : UInt32) (prog : String) (args : Array String) (logPath : String)
    (handed : Option ByteArray := none) : IO UInt32 := do
  checkCommand "spawnDetached" prog args
  checkCString "spawnDetached log path" logPath
  if prog.startsWith "-" then
    throw (IO.userError s!"spawnDetached: {prog} begins with '-', which a shell reads as an option")
  unless logPath.isEmpty do
    readyLog logMode logPath
  let log := if logPath.isEmpty then "/dev/null" else logPath
  let mask := String.ofList (Nat.toDigits 8 (0o777 - (logMode.toNat &&& 0o777)))
  unless ← threadRoom do
    throw (← noThread s!"spawnDetached for {prog}")
  let child ←
    holdingStdio <|
        IO.Process.spawn
          { cmd := "/bin/sh",
            args :=
              #["-c", detachScript, "sh", log, mask, if handed.isSome then "0" else "-", prog] ++
                args,
            stdin := .piped, stdout := .piped, stderr := .piped, setsid := true }
  let (input, child) ← child.takeStdin
  let started ←
    (do
          if let some bytes := handed then
            discard <|
                dedicated "spawnDetached"
                  (do
                    input.write bytes
                    input.flush)
          dedicated "spawnDetached" child.stderr.readBinToEnd).toBaseIO
  let errors ←
    match started with
    | .ok errors =>
      pure errors
    | .error failure =>
      discard <| child.stdout.readBinToEnd.toBaseIO
      discard <| child.wait.toBaseIO
      throw failure
  let out ← child.stdout.readBinToEnd
  let status ← child.wait
  let errors ← IO.ofExcept (← IO.wait errors)
  if status == 127 then
    throw (IO.userError s!"spawnDetached: {prog} is no executable file")
  let pid := ((String.fromUTF8? out).bind fun text => text.trimAscii.toString.toNat?).getD 0
  unless status == 0 && 0 < pid && pid ≤ 0x7FFFFFFF do
    let said := (String.fromUTF8? errors).getD s!"{errors.size} bytes, not UTF-8"
    throw (IO.userError s!"spawnDetached: /bin/sh exited {status}: {said.trimAscii.toString}")
  return pid.toUInt32

def awaitHanded (ms : Nat) : IO (Option ByteArray) := do
  let deadline := (← IO.monoMsNow) + ms
  repeat
    let now ← IO.monoMsNow
    if deadline ≤ now then
      return none
    let ready ← poll #[3] #[POLLIN] (Int32.ofNat (min 0x7FFFFFFF (deadline - now)))
    if ready.any (· != 0) then
      match ← read 3 65536 with
      | none =>
        return some ByteArray.empty
      | some bytes =>
        unless bytes.isEmpty do
          return some bytes
  return none

def checkPid (what : String) (pid : UInt32) : IO (PLift (0 < pid ∧ pid ≤ 0x7FFFFFFF)) := do
  if valid : 0 < pid ∧ pid ≤ 0x7FFFFFFF then
    return ⟨valid⟩
  throw (IO.userError s!"{what}: {pid} is not a process id (0 and negative values are selectors)")

def kill (pid sig : UInt32) : IO Unit := do
  let ⟨valid⟩ ← checkPid "kill" pid
  Boundary.kill pid sig valid

def alive (pid : UInt32) : IO Bool := do
  let ⟨valid⟩ ← checkPid "alive" pid
  Boundary.alive pid valid

inductive Reaped where
  | running
  | unreapable
  | exited (code : UInt8)
  | signaled (signal : UInt8)
  deriving Repr, DecidableEq

private def waitNohang (what : String) (pid : UInt32) (keep : Bool) : IO Reaped := do
  let ⟨valid⟩ ← checkPid what pid
  let status ← Boundary.waitpidNohang pid keep valid
  if status == -1 then
    return .running
  if status < 0 then
    return .unreapable
  if status < 256 then
    return .exited status.toInt.toNat.toUInt8
  return .signaled (status - 256).toInt.toNat.toUInt8

def reapNohang (pid : UInt32) : IO Reaped := waitNohang "reapNohang" pid false

def peekNohang (pid : UInt32) : IO Reaped := waitNohang "peekNohang" pid true

def signalChild (pid sig : UInt32) : IO Bool := do
  if (← peekNohang pid) == .unreapable then
    return false
  kill pid sig
  return true

def signalPipe : IO (UInt32 × UInt32) := do
  let packed ← Boundary.signalPipe
  return (packed.toUInt32, (packed >>> 32).toUInt32)

def signalRead (fd : UInt32) : IO ByteArray := Boundary.signalRead fd

def environ : IO (Array ByteArray) := Boundary.environ

private def keeping {α : Type} (keep : Array UInt32) (act : IO α) : IO α := do
  try
    for fd in keep do
      Boundary.closeOnExec fd false
    act
  finally
    for fd in keep do
      discard <| (Boundary.closeOnExec fd true).toBaseIO

def execImage (prog : String) (args : Array String) (keep : Array UInt32) : IO Unit := do
  checkCommand "execImage" prog args
  keeping keep (Boundary.execImage prog args)

def spawnKeeping (prog : String) (args : Array String) (keep : Array UInt32) :
    IO (UInt32 × UInt32) := do
  checkCommand "spawnKeeping" prog args
  match ← keeping keep (Boundary.spawnPiped prog args false false) with
  | .ok (first, _) =>
    return ((first >>> 32).toUInt32, first.toUInt32)
  | .error (_, why) =>
    throw (IO.userError s!"{prog}: {why}")

def spawnReport (report : UInt32) : IO (Option String) := Boundary.spawnReport report

def signalGroup (pgid sig : UInt32) : IO Bool := do
  if valid : 1 < pgid ∧ pgid ≤ 0x7FFFFFFF then
    Boundary.killGroup pgid sig valid
  else
    throw (IO.userError s!"signalGroup: {pgid} is not a process group linger may signal")

def waitpidNohang (pid : UInt32) : IO Int64 := do
  match ← reapNohang pid with
  | .running =>
    return -1
  | .unreapable =>
    return -2
  | .exited code =>
    return code.toNat.toInt64
  | .signaled signal =>
    return 128 + signal.toNat.toInt64

def monotonicMs : IO Nat := IO.monoMsNow

def nap (deadline step : Nat) : IO Bool := do
  match Os.Wait.next deadline step (← monotonicMs) with
  | none =>
    return false
  | some ms =>
    IO.sleep ms.toUInt32
    return true

private initialize realUid : IO.Ref (Option UInt32) ←
  IO.mkRef none

private def statusUid (status : String) : Option Nat :=
  ((status.splitOn "\n").find? (·.startsWith "Uid:")).bind fun line =>
    ((line.drop 4).toString.split (fun c => c == '\t' || c == ' ')).toStringList.findSome?
      String.toNat?

private def idRu : IO (Except String Nat) := do
  let piped ←
    match ← trySpawnPiped "/usr/bin/id" #["-ru"] true with
    | .ok piped =>
      pure piped
    | .error failure =>
      return .error failure.why
  close piped.input
  let drain (fd : UInt32) : IO ByteArray := do
    try
      let mut bytes := ByteArray.empty
      repeat
        let some chunk ← read fd 4096 | break
        if chunk.isEmpty then
          break
        bytes := bytes ++ chunk
      return bytes
    finally
      close fd
  let out ← (drain piped.output).toBaseIO
  let err ← (drain piped.errors).toBaseIO
  let reapBy (deadline : Nat) : IO Reaped := do
    let mut ended ← reapNohang piped.pid
    while ended == .running do
      unless ← nap deadline 10 do
        break
      ended ← reapNohang piped.pid
    return ended
  let mut ended ← reapBy ((← monotonicMs) + Os.hangMs)
  if ended == .running then
    discard <| (signalGroup piped.pid 9).toBaseIO
    ended ← reapBy ((← monotonicMs) + Os.hangMs)
  let said := ((err.toOption.bind String.fromUTF8?).getD "").trimAscii.toString
  match ended, (out.toOption.bind String.fromUTF8?).bind (·.trimAscii.toString.toNat?) with
  | .exited 0, some uid =>
    return .ok uid
  | _, _ =>
    return .error said

def getuid : IO UInt32 := do
  if let some uid← realUid.get then
    return uid
  let proc ←
    try
      pure (statusUid (← IO.FS.readFile "/proc/self/status"))
    catch _ =>
      pure none
  let account ←
    if proc.isSome then
      pure none
    else
      try
        pure ((← Std.Async.System.getCurrentUser).userId.map (·.toNat))
      catch _ =>
        pure none
  let uid ←
    match proc <|> account with
    | some uid =>
      pure uid
    | none =>
      match ← idRu with
      | .ok uid =>
        pure uid
      | .error said =>
        throw (IO.userError s!"getuid: /usr/bin/id -ru printed no user id: {said}")
  unless uid < UInt32.size do
    throw (IO.userError s!"getuid: {uid} is no user id")
  realUid.set (some uid.toUInt32)
  return uid.toUInt32

def stdinIsTty : IO Bool := do
  (← IO.getStdin).isTty

def chmod (path : @& String) (mode : UInt32) : IO Unit := IO.Prim.setAccessRights path mode

def getpid : IO UInt32 := IO.Process.getPID

private initialize procProbe : IO.Ref (Option Bool) ←
  IO.mkRef none

def procfs : IO Bool := do
  if let some known← procProbe.get then
    return known
  let found ← System.FilePath.isDir "/proc/self"
  procProbe.set (some found)
  return found

def lacks : IO (List Os.Lack) := return Os.Lack.of (← procfs)

private def fdFlags (info : String) : Option Nat :=
  (info.splitOn "\n").findSome? fun line =>
    (line.dropPrefix? "flags:").bind fun rest =>
      let digits := rest.toString.trimAscii.toString
      if !digits.isEmpty && digits.all (fun c => '0' ≤ c && c ≤ '7') then
        some (digits.foldl (fun n c => 8 * n + (c.toNat - '0'.toNat)) 0)
      else none

def closeInherited : IO Unit := do
  unless ← procfs do
    return
  for entry in ← System.FilePath.readDir "/proc/self/fd" do
    let some fd := entry.fileName.toNat? | continue
    if fd < 3 then
      continue
    let some info := (← (IO.FS.readFile s!"/proc/self/fdinfo/{fd}").toBaseIO).toOption | continue
    if let some flags := fdFlags info then
      if (flags &&& 0o2000000) == 0 then
        close fd.toUInt32

def accountHome : IO String := do
  try
    return (String.fromUTF8? (← Boundary.accountHome)).getD ""
  catch _ =>
    return ""

def foregroundGroup (fd : UInt32) : IO (Option UInt32) := do
  let group ← Boundary.tcgetpgrp fd
  return if 0 < group && group ≤ 0x7FFFFFFF then some group.toNatClampNeg.toUInt32 else none

def echoOf (fd : UInt32) : IO (Option Bool) := do
  let flag ← Boundary.ttyEcho fd
  return if flag < 0 then none else some (flag == 1)

def termGet (fd : UInt32) : IO ByteArray := Boundary.termGet fd

def readLink (path : String) : IO (Option String) := do
  checkCString "readLink path" path
  let target ← Boundary.readLink path
  return if target.isEmpty then none else some target

private def readUpTo (handle : IO.FS.Handle) (cap : Nat) : IO ByteArray := do
  let mut bytes := ByteArray.empty
  while bytes.size < cap do
    let chunk ← handle.read (cap - bytes.size).toUSize
    if chunk.isEmpty then
      break
    bytes := bytes ++ chunk
  return bytes

def cmdlineOf (pid : UInt32) : IO (List String) := do
  discard <| checkPid "cmdlineOf" pid
  unless ← procfs do
    return []
  let bytes ←
    try
      IO.FS.withFile s!"/proc/{pid}/cmdline" .read (readUpTo · 4096)
    catch _ =>
      pure ByteArray.empty
  let words :=
    (bytes.toList.splitOn 0).map fun word =>
      (String.fromUTF8? (ByteArray.mk word.toArray)).getD
        (String.ofList (word.map fun b => if b < 0x80 then Char.ofNat b.toNat else '\uFFFD'))
  return if words.getLast? == some "" then words.dropLast else words

def dirOf (pid : UInt32) : IO String := do
  discard <| checkPid "dirOf" pid
  unless ← procfs do
    return ""
  try
    return (← readLink s!"/proc/{pid}/cwd").getD ""
  catch _ =>
    return ""

def foreground (fd : UInt32) : IO (Option (UInt32 × List String × String)) := do
  unless ← procfs do
    return none
  let some group ← foregroundGroup fd | return none
  let words ← cmdlineOf group
  let dir ← dirOf group
  return if words.isEmpty && dir.isEmpty then none else some (group, words, dir)

private def procFile (path : String) : IO ByteArray := do
  try
    IO.FS.readBinFile path
  catch err =>
    match err with
    | .noFileOrDirectory .. =>
      return ByteArray.empty
    | _ =>
      throw err

private def socketInodes (pid : UInt32) : IO (Option (List Nat)) := do
  let entries ←
    try
      some <$> System.FilePath.readDir s!"/proc/{pid}/fd"
    catch err =>
      match err with
      | .noFileOrDirectory .. =>
        unless ← System.FilePath.pathExists "/proc/self/fd" do
          throw (IO.userError "listening: there is no /proc to read a process's descriptors from")
        pure none
      | _ =>
        throw err
  let some entries := entries | return none
  let mut inodes := []
  for entry in entries do
    if let some inode := (← readLink entry.path.toString).bind Os.Listen.socketInode then
      inodes := inode :: inodes
  return some inodes

def listening (pid : UInt32) : IO (List Os.Listen.Endpoint) := do
  let ⟨valid⟩ ← checkPid "listening" pid
  if System.Platform.isOSX then
    return ((← Boundary.socketsOf pid valid).toList.filterMap Os.Listen.ofReport).eraseDups
  let some held ← socketInodes pid | return []
  if held.isEmpty then
    return []
  let net := s!"/proc/{pid}/net"
  let rows :=
    Os.Listen.unixRows (← procFile s!"{net}/unix") ++
      Os.Listen.tcpRows (← procFile s!"{net}/tcp") ++
      Os.Listen.tcpRows (← procFile s!"{net}/tcp6") ++
      Os.Listen.udpRows (← procFile s!"{net}/udp") ++
      Os.Listen.udpRows (← procFile s!"{net}/udp6")
  return Os.Listen.report held rows

def gethostname : IO String := do
  try
    Std.Async.System.getHostName
  catch _ =>
    pure ""

def pause (ms : Nat) : IO Unit := IO.sleep ms.toUInt32

def Tool.cap : Nat := 64 * 1024

structure Tool.Ran where
  status : UInt32
  out : ByteArray
  err : ByteArray

private def Tool.drain (handle : IO.FS.Handle) (cap : Nat) : IO ByteArray := do
  let mut kept := ByteArray.empty
  while true do
    let chunk ← handle.read 4096
    if chunk.isEmpty then
      break
    if kept.size < cap then
      kept := kept ++ chunk.extract 0 (cap - kept.size)
  return kept

def Tool.run (exe : String) (args : Array String) (env : Array (String × Option String) := #[])
    (patienceMs : Nat := Os.Tool.patienceMs) (terminal : Bool := false) : IO (Option Tool.Ran) := do
  unless exe.startsWith "/" do
    throw (IO.userError s!"Tool.run: {exe} is not an absolute path")
  checkCommand "Tool.run" exe args
  unless ← threadRoom do
    throw (← noThread s!"Tool.run for {exe}")
  let child ←
    IO.Process.spawn
        { cmd := exe, args, cwd := some (System.FilePath.mk "/"), env,
          stdin := if terminal then .inherit else .null, stdout := .piped, stderr := .piped }
  let drains ←
    (do
          let out ← dedicated "Tool.run" (Tool.drain child.stdout Tool.cap)
          let err ← dedicated "Tool.run" (Tool.drain child.stderr Tool.cap)
          return (out, err)).toBaseIO
  let (out, err) ←
    match drains with
    | .ok both =>
      pure both
    | .error failure =>
      try
        child.kill
      catch _ =>
        pure ()
      discard <| child.wait.toBaseIO
      throw failure
  let deadline := (← monotonicMs) + patienceMs
  let mut exited ← child.tryWait
  while exited.isNone do
    unless ← nap deadline 5 do
      break
    exited ← child.tryWait
  let some status := exited |
    do
      try
        child.kill
      catch _ =>
        pure ()
      let reaped := (← monotonicMs) + 1000
      let mut gone := (← child.tryWait).isSome
      while !gone do
        unless ← nap reaped 5 do
          break
        gone := (← child.tryWait).isSome
      unless gone do
        discard <| (dedicated "Tool.run" child.wait).toBaseIO
      return none
  while !((← IO.hasFinished out) && (← IO.hasFinished err)) do
    unless ← nap deadline 5 do
      return none
  let some out := (← IO.wait out).toOption | return none
  let some err := (← IO.wait err).toOption | return none
  return some { status, out, err }

def getcwdOf (pid : UInt32) : IO String := do
  discard <| checkPid "getcwdOf" pid
  if ← procfs then
    return ← dirOf pid
  let ran ←
    try
      Tool.run "/usr/sbin/lsof" #["-b", "-w", "-a", "-p", toString pid, "-d", "cwd", "-Fn"]
    catch _ =>
      pure none
  let some ran := ran | return ""
  let lines := ((String.fromUTF8? ran.out).getD "").splitOn "\n"
  let named : Option String := lines.findSome? fun line => (line.dropPrefix? "n").map (·.toString)
  let some name := named | return ""
  unless name.startsWith "/" && name.utf8ByteSize < 1023 && (← System.FilePath.isDir name) do
    return ""
  return name

structure Watched where
  waiters : Array (Std.Async.Signal.Waiter × Std.Async.AsyncTask Int) := #[]

def handbackSignals : List Std.Async.Signal := [.sigterm, .sighup, .sigint]

private def watchOne (signal : Std.Async.Signal) :
    IO (Std.Async.Signal.Waiter × Std.Async.AsyncTask Int) := do
  let waiter ← Std.Async.Signal.Waiter.mk signal true
  try
    return (waiter, ← waiter.wait)
  catch err =>
    waiter.stop
    throw err

def watch (signals : List Std.Async.Signal) : IO Watched := do
  let mut waiters := #[]
  for signal in signals do
    if let .ok watched← (watchOne signal).toBaseIO then
      waiters := waiters.push watched
  return { waiters }

def Watched.came (w : Watched) : IO (Option UInt8) := do
  for (_, task) in w.waiters do
    if (← task.getState) == IO.TaskState.finished then
      if let .ok number← IO.wait task then
        if 0 < number && number < 256 then
          return some number.toNat.toUInt8
  return none

def Watched.stop (w : Watched) : IO Unit := do
  for (waiter, _) in w.waiters do
    try
      waiter.stop
    catch _ =>
      pure ()

def watching {α : Type} (signals : List Std.Async.Signal) (stopped : UInt8 → α)
    (body : Watched → IO α) : IO α := do
  let watched ← watch signals
  let result ← (body watched).toBaseIO
  watched.stop
  if let some signal← watched.came then
    return stopped signal
  IO.ofExcept result

structure Resizes where
  waiter : Option (Std.Async.Signal.Waiter × IO.Ref (Std.Async.AsyncTask Int)) := none

def Resizes.heard (r : Resizes) : Bool := r.waiter.isSome

def resizes : IO Resizes := do
  match ← (watchOne .sigwinch).toBaseIO with
  | .ok (waiter, task) =>
    return { waiter := some (waiter, ← IO.mkRef task) }
  | .error _ =>
    return {}

def Resizes.came (r : Resizes) : IO Bool := do
  let some (waiter, task) := r.waiter | return false
  if (← (← task.get).getState) != IO.TaskState.finished then
    return false
  let mut next ← waiter.wait
  if (← next.getState) == IO.TaskState.finished then
    next ← waiter.wait
  task.set next
  return true

def Resizes.stop (r : Resizes) : IO Unit := do
  if let some (waiter, _) := r.waiter then
    try
      waiter.stop
    catch _ =>
      pure ()

def raiseSignal (signal : UInt8) : IO Unit := do
  try
    (← IO.getStdout).flush
    (← IO.getStderr).flush
  catch _ =>
    pure ()
  kill (← getpid) signal.toUInt32

def realtimeS : IO UInt64 := do
  return UInt64.ofNat (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val.toNat

def stdinFd : UInt32 := 0

def stdoutFd : UInt32 := 1

def stderrFd : UInt32 := 2

private def sigttou : UInt32 := 22

structure ProcStat where
  parent : Nat
  group : Nat
  session : Nat
  deriving Repr, DecidableEq

private def statFields (stat : String) : Option ProcStat :=
  match stat.splitOn ")" with
  | [] | [_] => none
  | pieces =>
    match ((pieces.getLast?.getD "").splitOn " ").filter (· != "") with
    | _ :: parent :: group :: session :: _ => do
      return { parent := ← parent.toNat?, group := ← group.toNat?, session := ← session.toNat? }
    | _ => none

private def statOf (pid : Nat) : IO (Option ProcStat) := do
  match ← (IO.FS.readFile s!"/proc/{pid}/stat").toBaseIO with
  | .ok text =>
    return statFields text
  | .error _ =>
    return none

def procStat (pid : UInt32) : IO (Option ProcStat) := do
  discard <| checkPid "procStat" pid
  statOf pid.toNat

def groupMembers (pgid : UInt32) : IO (List UInt32) := do
  let .ok (.found names) ← (listFound "/proc").toBaseIO | return []
  let mut found := []
  for name in names do
    let some pid := name.toNat? | continue
    if (← statOf pid).any (·.group == pgid.toNat) then
      found := pid.toUInt32 :: found
  return found

def descriptors (pid : UInt32) : IO (Option (List (Nat × String))) := do
  discard <| checkPid "descriptors" pid
  let some entries := (← (System.FilePath.readDir s!"/proc/{pid}/fd").toBaseIO).toOption
    | return none
  let mut held := []
  for entry in entries do
    let some fd := entry.fileName.toNat? | continue
    if let some link := (← (readLink entry.path.toString).toBaseIO).toOption.join then
      held := (fd, link) :: held
  return some held

inductive Withheld where
  | unsupported
  | failed (words : String)
  deriving Repr, DecidableEq

structure Pidfd where
  pid : UInt32
  fd : UInt32
  deriving Repr, DecidableEq

def pidfdOpen (pid : UInt32) : IO (Except Withheld Pidfd) := do
  let ⟨valid⟩ ← checkPid "pidfdOpen" pid
  return match ← Boundary.pidfdOpen pid valid with
    | .ok fd => .ok { pid, fd }
    | .error (1, _) => .error .unsupported
    | .error (_, words) => .error (.failed words)

def Pidfd.signal (p : Pidfd) (sig : UInt32) : IO Bool := Boundary.pidfdSignal p.fd sig

def Pidfd.alive (p : Pidfd) : IO Bool := p.signal 0

def Pidfd.close (p : Pidfd) : IO Unit := Os.Shell.close p.fd

def sigstop : UInt32 := if System.Platform.isOSX then 17 else 19

def sigcont : UInt32 := if System.Platform.isOSX then 19 else 18

def sigkill : UInt32 := 9

structure Pin where
  pid : UInt32
  pidfd : Option Pidfd
  judge : IO Bool

private def holds (action : IO Bool) : IO Bool := do
  try
    action
  catch _ =>
    return false

private def holdsThen (first next : IO Bool) : IO Bool := do
  try
    if ← first then
      next
    else
      return false
  catch _ =>
    return false

def pin (pid : UInt32) (judge : IO Bool) : IO (Option Pin) := do
  match ← pidfdOpen pid with
  | .ok fd =>
    if ← holdsThen judge fd.alive then
      return some { pid, pidfd := some fd, judge }
    fd.close
    return none
  | .error .unsupported =>
    if ← holdsThen judge (alive pid) then
      return some { pid, pidfd := none, judge }
    return none
  | .error _ =>
    return none

def Pin.signal (p : Pin) (sig : UInt32) : IO Bool := do
  match p.pidfd with
  | some fd =>
    fd.signal sig
  | none =>
    unless ← holds p.judge do
      return false
    kill p.pid sig
    return true

def Pin.alive (p : Pin) : IO Bool := do
  match p.pidfd with
  | some fd =>
    holds fd.alive
  | none =>
    holdsThen p.judge (Os.Shell.alive p.pid)

def Pin.close (p : Pin) : IO Unit := do
  if let some fd := p.pidfd then
    fd.close

def withPin {α : Type} (pid : UInt32) (judge : IO Bool) (f : Pin → IO α) : IO (Option α) := do
  let some p ← pin pid judge | return none
  try
    return some (← f p)
  finally
    p.close

private def statusHex (status key : String) : Option Nat :=
  (status.splitOn "\n").findSome? fun line =>
    (line.dropPrefix? key).bind fun rest =>
      let digits := rest.toString.trimAscii.toString
      let digit (c : Char) : Option Nat :=
        if c.isDigit then some (c.toNat - '0'.toNat)
        else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
      if digits.isEmpty then none
      else digits.foldl (fun n c => n.bind fun n => (digit c).map (16 * n + ·)) (some 0)

private def psNumber (field : String) : IO (Option Nat) := do
  let some ran ← Tool.run "/bin/ps" #["-o", s!"{field}=", "-p", toString (← getpid)] | return none
  if ran.status != 0 then
    return none
  return ((String.fromUTF8? ran.out).getD "").trimAscii.toString.toNat?

private initialize groupProbe : IO.Ref (Option UInt32) ←
  IO.mkRef none

private def ownGroup : IO UInt32 := do
  if let some group← groupProbe.get then
    return group
  let group ←
    if ← procfs then
      pure ((← statOf (← getpid).toNat).map (·.group))
    else
      psNumber "pgid"
  let some group := group.filter (fun g => 0 < g && g ≤ 0x7FFFFFFF)
    | throw (IO.userError "ownGroup: neither /proc nor /bin/ps tells this process's group")
  groupProbe.set (some group.toUInt32)
  return group.toUInt32

private def ttouStops (group : UInt32) : IO Bool := do
  unless ← procfs do
    return (← psNumber "jobc").any (0 < ·)
  let status ←
    try
      IO.FS.readFile "/proc/thread-self/status"
    catch _ =>
      IO.FS.readFile "/proc/self/status"
  let bit := 1 <<< (sigttou.toNat - 1)
  for key in ["SigBlk:", "SigIgn:", "SigCgt:"] do
    let some mask := statusHex status key | return false
    if mask &&& bit != 0 then
      return false
  let me := (← getpid).toNat
  let some own ← statOf me | return false
  let mut member := me
  let mut seen : List Nat := []
  while !seen.contains member do
    seen := member :: seen
    let some stat ← statOf member | return false
    let some above ← statOf stat.parent | return false
    if above.group != group.toNat then
      return above.session == own.session
    member := stat.parent
  return false

private def stopSelf (group : UInt32) : IO Unit := do
  let send : IO Unit :=
    if 1 < group then discard <| signalGroup group sigttou
    else do
      kill (← getpid) sigttou
  unless ← procfs do
    send
    return
  let waiter ← Std.Async.Signal.Waiter.mk .sigcont false
  try
    let continued ← waiter.wait
    send
    while (← continued.getState) != IO.TaskState.finished do
      unless ← ttouStops group do
        return
      pause 10
  finally
    waiter.stop

private def holdForeground (fd : UInt32) : IO Unit := do
  let me ← getpid
  let mut stopped := false
  while true do
    let some front ← foregroundGroup fd | return
    if front == me then
      return
    let own ← ownGroup
    if front == own || (stopped && !(← procfs)) then
      return
    unless ← ttouStops own do
      return
    stopped := true
    stopSelf own

private def stty (args : Array String) : IO String := do
  holdForeground stdinFd
  Boundary.termSet stdinFd (← termGet stdinFd)
  let hung := IO.userError s!"stty did not end within {Os.Tool.patienceMs} ms"
  let some ran ←
    Tool.run "/bin/sh" (#["-c", "trap '' TTOU; exec /bin/stty \"$@\"", "sh"] ++ args) (terminal :=
        true) | throw hung
  unless ran.status == 0 do
    let said := ((String.fromUTF8? ran.err).getD "").trimAscii.toString
    throw (IO.userError s!"stty exited {ran.status}: {said}")
  return (String.fromUTF8? ran.out).getD ""

structure TermState where
  saved : ByteArray

private def rawOperands : Array String :=
  if System.Platform.isOSX then #["raw"]
  else
    #["-ignbrk", "-brkint", "-parmrk", "-istrip", "-inlcr", "-igncr", "-icrnl", "-ixon", "-opost",
      "-echo", "-echonl", "-icanon", "-isig", "-iexten", "-parenb", "cs8", "min", "1", "time", "0"]

def termRaw (fd : UInt32) : IO TermState := do
  unless fd == stdinFd do
    throw (IO.userError s!"termRaw: {fd} is not standard input, which stty sets")
  holdForeground fd
  let saved ← termGet fd
  try
    discard <| stty rawOperands
  catch err =>
    try
      Boundary.termSet fd saved
    catch _ =>
      pure ()
    throw err
  return { saved }

def termRestore (fd : UInt32) (state : TermState) : IO Unit := do
  unless fd == stdinFd do
    throw (IO.userError s!"termRestore: {fd} is not standard input, which termRaw sets")
  Boundary.termSet fd state.saved

end Os.Shell
