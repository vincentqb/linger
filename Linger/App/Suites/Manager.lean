module

import Linger.Os.CoreCode.Answer
import Linger.Os.CoreCode.Env
import Linger.App.CoreCode.Commands
import Linger.App.CoreCode.Cli
import Linger.Selector.WorldCode
import Linger.App.WorldCode.Api
import Linger.Selector.CoreCode.Picker
import Linger.Import.WorldCode
import Linger.Display.CoreCode.Listing
import Linger.Display.CoreCode.View
import Linger.Target.CoreCode.Name
import Linger.Target.CoreCode.Remote
import Linger.Target.CoreSpec
import Terminal.CoreCode.Title
import Terminal.CoreCode.Mediation
import Linger.Session.WorldCode.Names
import Linger.Import.CoreCode.Resurrect
import Linger.Session.CoreCode.Checkpoint
import Linger.Session.CoreCode.Build
import Linger.Import.Suites.Recipes
import Std.Sync.Mutex
import Os.WorldCode.Checks.Guard

public section

namespace Linger.App.Suites.Manager

open Terminal
open Verify.Harness
open Os.Shell
open Terminal.Render (modeSet csiNum screenText)
open Terminal.Vt (Vt)
open Verify.Harness renaming shellQuote → quote

private initialize launchMutex : Std.Mutex Unit ←
  Std.Mutex.new ()

private def withLaunchLock {α : Type} (action : IO α) : IO α :=
  launchMutex.atomically fun _ => action

private def rowText (vt : Vt) (row : Nat) : String :=
  String.fromUTF8! (ByteArray.mk (Terminal.Render.rowText (vt.getRow row)).toArray)

private def call (args : List String) : String :=
  "CALL\x00linger\x00" ++ String.intercalate "\x00" args ++ "\x00\n"

private def jsonListing (records : List (List (String × String))) : String :=
  Linger.Display.Listing.jsonLines (records.map Linger.Display.Listing.Record.ofRow)

private def namesListing (names : List String) : String :=
  jsonListing (names.map fun name => [("name", name)])

private def listed : String := call ["ls", "-r", "--porcelain"]

private def attachVisit (target : List String) : String :=
  listed ++ call ("attach" :: "--" :: target) ++ listed

private def appendText (path : System.FilePath) (text : String) : IO Unit := do
  let file ← IO.FS.Handle.mk path .append
  file.putStr text
  file.flush

private def numberFile (path : System.FilePath) (fallback : Nat := 0) : IO Nat := do
  return (← readText path).trimAscii.toString.toNat? |>.getD fallback

private def writeWhole (path : System.FilePath) (text : String) : IO Unit := do
  let next : System.FilePath := s!"{path}-next"
  IO.FS.writeFile next text
  IO.FS.rename next path

private def writeListing (root : System.FilePath) (text : String) (rc : Nat) : IO Unit := do
  writeWhole (root / "listing-rc") (toString rc)
  writeWhole (root / "listing") text

private def snapshot (root : System.FilePath) : IO String := do
  let some stty ←
    IO.getEnv "MANAGER_TEST_STTY" | throw (IO.userError "manager probe has no stty observer")
  let terminal ← readText (root / "terminal-path")
  if terminal.isEmpty then
    throw (IO.userError "manager probe has no observed terminal path")
  let result ←
    withLaunchLock <|
        IO.Process.output
          { cmd := "/bin/sh", args := #["-c", s!"exec {quote stty} -g <{quote terminal}"] }
  if result.exitCode != 0 || result.stdout.trimAscii.isEmpty then
    throw (IO.userError s!"manager terminal observation failed: {result.stderr}")
  return withoutPendin result.stdout.trimAscii.toString

private def conversationMs : Nat := 10 * hangMs

private def commandCeiling : Nat := 2 * conversationMs / 1000

private def waitChild {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg) (ms : Nat) :
    IO UInt32 := return (← waitOrKill child ms).getD 99

private def awaitChild {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg)
    (what : String) : IO UInt32 := do
  match ← waitOrKill child hangMs with
  | some rc =>
    return rc
  | none =>
    hung what
    return 99

private def listingArgs (args : List String) : Bool :=
  match args with
  | ["ls", "-r", "--porcelain"] | ["ls", "--porcelain"] => true
  | _ => false

private def recordCommand (root : System.FilePath) (args : List String) : IO UInt32 := do
  let count ← numberFile (root / "command-count")
  if count ≥ commandCeiling then
    throw (IO.userError s!"manager probe ran {count} commands, a picker that does not pause")
  writeWhole (root / "command-count") (toString (count + 1))
  appendText (root / "calls") (call args)
  IO.FS.writeFile (root / s!"termios-{count + 1}") (← snapshot root)
  let ttyIn ← (← IO.getStdin).isTty
  let ttyOut ← (← IO.getStdout).isTty
  IO.FS.writeFile (root / s!"ttys-{count + 1}") s!"{ttyIn},{ttyOut}"
  if listingArgs args then
    let serial := (← numberFile (root / "list-count")) + 1
    let pid ← getpid
    let started ← monotonicMs
    let own := root / s!"listing-{serial}"
    let text ← readText (if ← own.pathExists then own else root / "listing")
    let rc ← numberFile (root / "listing-rc")
    writeWhole (root / "list-count") (toString serial)
    appendText (root / "list-starts") s!"{serial}\t{pid}\t{started}\n"
    let overlap ←
      try
        IO.FS.createDir (root / "listing-active")
        pure false
      catch _ =>
        appendText (root / "listing-overlap") s!"{serial}\t{pid}\n"
        pure true
    try
      let output ← IO.getStdout
      let holdFrom ← numberFile (root / "hold-listing-from")
      if holdFrom > 0 && serial ≥ holdFrom then
        output.putStr (← readText (root / "listing-prefix"))
        output.flush
        writeWhole (root / s!"list-started-{serial}") (toString pid)
        let released ←
          waitFor outlastMs do
              return (← (root / s!"release-listing-{serial}").pathExists) ||
                  (← (root / "release-all-listings").pathExists)
        unless released do
          return 96
      else
        writeWhole (root / s!"list-started-{serial}") (toString pid)
      output.putStr text
      output.flush
      writeWhole (root / s!"list-completed-{serial}") (toString (← monotonicMs))
      return UInt32.ofNat rc
    finally
      writeWhole (root / s!"list-ended-{pid}") (toString (← monotonicMs))
      unless overlap do
        IO.FS.removeDir (root / "listing-active")
  match args with
  | ["attach", _] | ["attach", "--", _] =>
    let count ← numberFile (root / "attach-count")
    writeWhole (root / "attach-count") (toString (count + 1))
    IO.FS.writeFile (root / s!"attach-termios-{count + 1}") (← snapshot root)
    IO.FS.writeFile (root / s!"attach-ttys-{count + 1}") s!"{ttyIn},{ttyOut}"
    if ← (root / "after-attach-listing").pathExists then
      writeListing root (← readText (root / "after-attach-listing"))
          (← numberFile (root / "after-attach-listing-rc"))
    writeAll stdoutFd s!"\r\nMANAGER-ATTACH-{count + 1}\r\n".toUTF8
    IO.FS.writeFile (root / "attach-cwd") (← IO.currentDir).toString
    return UInt32.ofNat (← numberFile (root / "attach-rc") 7)
  | _ =>
    return 98

private def launch (root : System.FilePath) (manager mode : String) (args : List String) :
    IO UInt32 := do
  let some tty ←
    IO.getEnv "MANAGER_TEST_TTY" | throw (IO.userError "manager probe has no tty observer")
  let observer ←
    withLaunchLock <|
        IO.Process.spawn { cmd := tty, stdin := .inherit, stdout := .piped, stderr := .piped }
  let rc ← waitChild observer hangMs
  let terminal := (← observer.stdout.readToEnd).trimAscii.toString
  let error ← observer.stderr.readToEnd
  if rc != 0 || !terminal.startsWith "/dev/" || terminal == "/dev/tty" then
    throw (IO.userError s!"manager terminal path observation failed: {terminal} {error}")
  IO.FS.writeFile (root / "terminal-path") terminal
  IO.FS.writeFile (root / "before") (← snapshot root)
  let (cmd, args) :=
    if mode == "readonly-output" then
      ("/bin/sh", #["-c", "exec \"$@\" 1</dev/tty", "--", manager] ++ args.toArray)
    else
      if mode == "stdin-only" then
        ("/bin/sh",
          #["-c", s!"exec \"$@\" >{quote (root / "stdout").toString}", "--", manager] ++
            args.toArray)
      else (manager, args.toArray)
  let valueOf (file : String) : IO (Option String) := do
    if ← (root / file).pathExists then
      return some (← IO.FS.readFile (root / file))
    return none
  let noColor ← valueOf "no-color"
  let term ← valueOf "term"
  let session ← valueOf "linger-session"
  let child ←
    withLaunchLock <|
        spawnGuarded
          { cmd, args,
            env :=
              #[("LINGER_SESSION", session), ("LINGER_NO_DETACH_KEY", none), ("NO_COLOR", noColor),
                ("TERM", term)],
            stdin := if mode == "stdout-only" then .null else .inherit }
  writeWhole (root / "manager-pid") (toString child.pid)
  let rc ← waitChild child conversationMs
  IO.FS.writeFile (root / "after") (← snapshot root)
  IO.FS.writeFile (root / "result") (toString rc)
  writeAll stdoutFd s!"\r\nMANAGER-EXIT:{rc}\r\n".toUTF8
  return rc

private def sessionProgram (root : System.FilePath) : IO UInt32 := do
  writeWhole (root / "session-program-pid") (toString (← getpid))
  writeAll stdoutFd "MANAGER-PROGRAM-READY\n".toUTF8
  let input ← IO.getStdin
  while true do
    let line ← input.getLine
    if line.isEmpty || line.trimAscii.toString == "stop-program" then
      return 0
    IO.FS.writeFile (root / "session-program-response") line.trimAscii.toString
  return 0

def probe (args : List String) : IO UInt32 := do
  let some dir ← IO.getEnv "MANAGER_TEST_CASE" |
    IO.eprintln "manager probe has no private case directory";
    return 98
  let root := System.FilePath.mk dir
  try
    match args with
    | "command" :: rest =>
      recordCommand root rest
    | "launch" :: manager :: mode :: rest =>
      launch root manager mode rest
    | ["picker", executable] =>
      let answer ←
        Linger.Selector.Shell.run executable Linger.Session.Shell.Names.nameOf Linger.App.cli.ofCode
            Linger.App.Commands.chooserList Linger.App.Commands.chooserAttach
      return answer.code
    | ["session-program"] =>
      sessionProgram root
    | _ =>
      pure 98
  catch err =>
    appendText (root / "probe-errors") s!"{err}\n"
    if args.head? == some "picker" then
      IO.eprintln s!"picker probe: {err}"
      return 1
    if args.head? == some "launch" then
      IO.FS.writeFile (root / "result") "98"
      writeAll stdoutFd "\r\nMANAGER-EXIT:98\r\n".toUTF8
    else
      IO.eprintln s!"manager probe: {err}"
    return 98

private initialize observerPaths : IO.Ref (Option (String × String)) ←
  IO.mkRef none

private def observers : IO (String × String) := do
  if let some paths← observerPaths.get then
    return paths
  let find (tool what : String) : IO String := do
    let out ←
      withLaunchLock <|
          IO.Process.output { cmd := "/bin/sh", args := #["-c", s!"command -v {tool}"] }
    if out.exitCode != 0 || out.stdout.trimAscii.isEmpty then
      throw (IO.userError s!"{tool} is required to observe {what}")
    return out.stdout.trimAscii.toString
  let paths :=
    (← find "stty" "manager terminal restoration", ← find "tty" "the manager terminal path")
  observerPaths.set (some paths)
  return paths

private structure Fixture where
  root : System.FilePath
  manager : String
  self : String
  pickerExecutable : String
  executable : String
  managerArgs : Array String := #[]
  cwd : Option System.FilePath := none
  env : Array (String × Option String)

private def Fixture.make (e : Env) (slug : String) : IO Fixture := do
  let root := System.FilePath.mk e.dir / slug
  makeClosed root.toString
  let bin := root / "bin"
  IO.FS.createDirAll bin
  let self := (← IO.appPath).toString
  let pickerExecutable := (← IO.getEnv "MANAGER_TEST_PICKER").getD self
  let executable := ((← IO.FS.realPath root) / "record command").toString
  let (stty, tty) ← observers
  writeProgram executable s!"#!/bin/sh\nexec {quote self} --manager-probe command \"$@\"\n"
  IO.FS.writeFile (root / "listing") (namesListing ["Alpha", "Beta", "Gamma"])
  IO.FS.writeFile (root / "listing-rc") "0"
  IO.FS.writeFile (root / "attach-rc") "7"
  IO.FS.writeFile (root / "term") "xterm-256color"
  let env :=
    e.procEnv ++
      #[("PATH", some bin.toString), ("HOME", some root.toString), ("TERM", some "xterm-256color"),
        ("LINGER_SESSION", none), ("LINGER_NO_DETACH_KEY", none),
        ("MANAGER_TEST_CASE", some root.toString), ("MANAGER_TEST_STTY", some stty),
        ("MANAGER_TEST_TTY", some tty)]
  return { root, manager := e.bin, self, pickerExecutable, executable, env }

private def Fixture.picker (f : Fixture) : Fixture :=
  { f with
    manager := f.pickerExecutable, managerArgs := #["--manager-probe", "picker", f.executable] }

private def Fixture.calls (f : Fixture) : IO String := readText (f.root / "calls")

private def Fixture.visits (f : Fixture) : IO String := do
  let listing (record : String) :=
    [["ls", "-r", "--porcelain"], ["ls", "--porcelain"]].any fun args =>
      record == ((call args).dropEnd 1).toString
  let mut records : List String := []
  for record in lines (← f.calls) do
    unless listing record && records.getLast?.any listing do
      records := records ++ [record]
  return String.intercalate "\n" records ++ if records.isEmpty then "" else "\n"

private def Fixture.listing (f : Fixture) (text : String) (rc : Nat := 0) : IO Unit := do
  writeListing f.root text rc

private def Fixture.listingFor (f : Fixture) (serial : Nat) (text : String) : IO Unit := do
  writeWhole (f.root / s!"listing-{serial}") text

private def Fixture.colorEnv (f : Fixture) (noColor term : Option String) : IO Unit := do
  for (file, value) in [("no-color", noColor), ("term", term)] do
    match value with
    | some value =>
      IO.FS.writeFile (f.root / file) value
    | none =>
      if ← (f.root / file).pathExists then
        IO.FS.removeFile (f.root / file)

private def Fixture.afterAttach (f : Fixture) (text : String) (rc : Nat := 0) : IO Unit := do
  IO.FS.writeFile (f.root / "after-attach-listing") text
  IO.FS.writeFile (f.root / "after-attach-listing-rc") (toString rc)

private def Fixture.piped (f : Fixture) (args : Array String) : IO (UInt32 × String × String) := do
  let child ←
    withLaunchLock <|
        spawnGuarded
          { cmd := f.manager, args := f.managerArgs ++ args, cwd := f.cwd, env := f.env,
            stdin := .null, stdout := .piped, stderr := .piped }
  let rc ← awaitChild child s!"linger {" ".intercalate args.toList} to end"
  return (rc, ← child.stdout.readToEnd, ← child.stderr.readToEnd)

private structure Session where
  fixture : Fixture
  client : Client
  output : IO.Ref ByteArray

private def Fixture.start (f : Fixture) (args : Array String := #[]) (mode : String := "both")
    (cols : UInt32 := 80) (rows : UInt32 := 12) : IO Session := do
  let env ← Os.Checks.envWith (f.env.map fun (key, value) => (value.map (s!"{key}={·}")).getD key)
  let (pid, fd) ←
    withLaunchLock <|
        spawnPtyGuarded cols rows (f.cwd.map (·.toString) |>.getD "") f.self
          (#["--manager-probe", "launch", f.manager, mode] ++ f.managerArgs ++ args) (env :=
          some env)
  return { fixture := f, client := { pid, fd }, output := ← IO.mkRef ByteArray.empty }

private def Session.mark (s : Session) : IO Nat := return (← s.output.get).size

private def Session.untilOutput (s : Session) (ready : ByteArray → Bool) (start : Nat := 0)
    (what := "the command's output") : IO Bool := do
  let _ ←
    s.client.awaitText s.output (fun tail => ready tail || hasText tail "MANAGER-EXIT:") start what
  let output ← s.output.get
  return ready (output.extract start output.size)

private def Session.untilAny (s : Session) (needles : List String) (start : Nat := 0) : IO Bool :=
  s.untilOutput (fun output => needles.any (hasText output)) start
    s!"the terminal to show one of {needles}"

private def Session.until (s : Session) (needle : String) (start : Nat := 0) : IO Bool :=
  s.untilAny [needle] start

private def Session.observe (s : Session) (ms : Nat) : IO Unit := do
  let deadline := (← monotonicMs) + ms
  let fds := #[s.client.fd]
  while (← monotonicMs) < deadline do
    let events ← poll fds #[POLLIN] 10
    if events[0]! &&& (POLLIN ||| POLLERR ||| POLLHUP) != 0 then
      match ← read s.client.fd 65536 with
      | none =>
        return
      | some bytes =>
        s.output.modify (· ++ bytes)

private def Session.untilScreen (s : Session) (ready : Vt → Bool) (start : Nat := 0)
    (what := "the screen a check waits for") : IO Bool := do
  let (cols, rows) ← winsizeGet s.client.fd
  let shows := fun (output : ByteArray) =>
    output.size > start && ready ((Vt.init cols.toNat rows.toNat).feedBytes output)
  let _ ←
    await what do
        s.observe 20
        let output ← s.output.get
        return shows output || hasText (output.extract start output.size) "MANAGER-EXIT:"
  return shows (← s.output.get)

private def Session.untilRow (s : Session) (text : String) (start : Nat := 0) : IO Bool :=
  s.untilScreen (fun vt => (List.range vt.rowCount).any fun row => has (rowText vt row) text) start
    s!"a row to show {text}"

private def Session.await (s : Session) (what : String) (p : IO Bool) : IO Bool :=
  Verify.Harness.await what do
    s.observe 20
    p

private def Session.idle (s : Session) : IO Bool := do
  let serial := (← numberFile (s.fixture.root / "list-count")) + 2
  s.await s!"listing {serial} to start, or the chooser to end" do
      return (← (s.fixture.root / s!"list-started-{serial}").pathExists) ||
          (← (s.fixture.root / "result").pathExists)

private def Session.send (s : Session) (bytes : ByteArray) : IO Unit :=
  discard <| s.client.put bytes "the chooser's terminal to take keys"

private def Session.text (s : Session) (text : String) : IO Unit := s.send text.toUTF8

private def Session.prompt (s : Session) (query : String := "") (start : Nat := 0) : IO Bool :=
  s.untilScreen
    (fun vt =>
      let rows := (List.range vt.rowCount).map (rowText vt)
      rows.any
          (fun row =>
            if query.isEmpty then row.startsWith "  › Find" else row.startsWith s!"  › {query} ") &&
        rows.any fun row =>
          ["  ↵ attach", "  ↵ create", "  Type a valid name"].any fun help => row.startsWith help)
    start s!"the prompt{if query.isEmpty then "" else s!" of {query}"} over a loaded listing"

private def Session.selected (s : Session) (label : String) (start : Nat := 0) : IO Bool :=
  s.untilScreen
    (fun vt =>
      (List.range vt.rowCount).any fun row =>
        let text := rowText vt row
        let col := if label.startsWith "+ Create " then 4 else 8
        let rest := String.ofList (text.toList.drop col)
        text.startsWith "  ▸ " && (rest == label || rest.startsWith (label ++ " ")) &&
          (vt.getCell 2 row).pen.reverse &&
          (vt.getCell col row).pen.reverse)
    start s!"{label} to be highlighted"

private def Session.typeQuery (s : Session) (text query : String) : IO Bool := do
  let start ← s.mark
  s.text text
  s.prompt query start

private def sameRow (a b : Vt) (row : Nat) : Bool :=
  (List.range a.colCount).all fun col => a.getCell col row == b.getCell col row

private def Session.paintedOnly (s : Session) (start : Nat) : IO Bool := do
  let (cols, rows) ← winsizeGet s.client.fd
  let output ← s.output.get
  let screen := fun (bytes : ByteArray) => (Vt.init cols.toNat rows.toNat).feedBytes bytes
  let before := screen (output.extract 0 start)
  let after := screen output
  let covered := screen (ByteArray.mk (List.replicate (cols.toNat * rows.toNat) 0x58).toArray)
  let painted := covered.feedBytes (output.extract start output.size)
  return (List.range after.rowCount).all fun row =>
      if sameRow before after row then sameRow covered painted row else sameRow after painted row

private def fullFrame : List UInt8 := Terminal.Render.csiNum 0 0x6D ++ Terminal.Render.csiPlain 0x48

private def Session.result (s : Session) : IO (Option Nat) := do
  let _ ← s.until "MANAGER-EXIT:"
  let _ ← s.client.reap
  return (← readText (s.fixture.root / "result")).toNat?

private def Fixture.signal (f : Fixture) (pid : Nat) (sig : UInt32) : IO Bool := do
  if 0 < pid && pid ≤ 0x7FFFFFFF then
    let leaf := UInt32.ofNat pid
    try
      let sent ← withPin leaf (ownIn [f.root.toString] leaf) (·.signal sig)
      return sent.getD false
    catch _ =>
      return false
  return false

private def Session.retire (s : Session) : IO Unit := do
  IO.FS.writeFile (s.fixture.root / "release-all-listings") ""
  let exited := fun (tail : ByteArray) => hasText tail "MANAGER-EXIT:"
  unless ← (s.fixture.root / "result").pathExists do
    try
      s.text "\x03"
    catch _ =>
      pure ()
    let _ ← s.client.readUntil s.output exited 0 hangMs
    unless ← (s.fixture.root / "result").pathExists do
      discard <| s.fixture.signal (← numberFile (s.fixture.root / "manager-pid")) 15
      let _ ← s.client.readUntil s.output exited 0 hangMs
  IO.FS.writeBinFile (s.fixture.root / "terminal.bin") (← s.output.get)
  s.client.bye (sendDetach := false)
  for record in lines (← readText (s.fixture.root / "list-starts")) do
    if let [_, pid, _] := record.splitOn "\t" then
      if let some pid := pid.toNat? then
        if pid > 0 && !(← (s.fixture.root / s!"list-ended-{pid}").pathExists) then
          discard <| s.fixture.signal pid 9

private def clientsReach (owned : Env) (name count : String) : IO Bool :=
  await s!"{name} to count {count} clients" do
    return (← withLaunchLock (owned.info name "clients")) == some count

private def withSession (f : Fixture) (args : Array String) (body : Session → IO Bool)
    (mode : String := "both") (cols : UInt32 := 80) (rows : UInt32 := 12) : IO Bool := do
  let s ← f.start args mode cols rows
  try
    body s
  finally
    s.retire

private def withPrompt (f : Fixture) (args : Array String) (body : Session → IO Bool)
    (mode : String := "both") (cols : UInt32 := 80) (rows : UInt32 := 12) : IO Bool :=
  withSession f args
    (fun s => do
      unless ← s.prompt do
        return false
      body s)
    mode cols rows

private def escapedTail (bytes : ByteArray) (n : Nat) : String :=
  (bytes.extract (bytes.size - n) bytes.size).foldl
    (fun text byte =>
      if 0x20 ≤ byte && byte < 0x7F then text.push (Char.ofNat byte.toNat)
      else
        let hex := Nat.toDigits 16 byte.toNat
        text ++ "\\x" ++ String.ofList (if hex.length < 2 then '0' :: hex else hex))
    ""

private def explain (root : System.FilePath) (slug : String) : IO Unit := do
  if !(← root.isDir) then
    return
  let observations := (← root.readDir).filter (·.fileName.endsWith "-observation")
  for entry in observations.qsort (·.fileName < ·.fileName) do
    for line in lines (← readText entry.path) do
      IO.println s!"note: manager {slug}: {entry.fileName}: {line}"
  if ← (root / "terminal.bin").pathExists then
    let tail := escapedTail (← IO.FS.readBinFile (root / "terminal.bin")) 1200
    IO.println s!"note: manager {slug}: terminal tail: {tail}"

private def check (e : Env) (slug label : String) (body : Fixture → IO Bool) : IO Unit := do
  let ok ←
    try
      body (← Fixture.make e slug)
    catch err =>
      IO.println s!"note: manager {slug}: {err}"
      pure false
  unless ok do
    explain (System.FilePath.mk e.dir / slug) slug
  expect ok label

private def inTime (ns : Nat) : Bool := ns ≤ (Linger.Selector.Shell.escapeMs - 1) * 1000000

private def msText (ns : Nat) : String := s!"{ns / 1000000}.{ns / 100000 % 10} ms"

private def Session.split (s : Session) (gaps : IO.Ref (Array Nat)) (first second : ByteArray)
    (pause : Nat := 50) : IO Bool := do
  let start ← IO.monoNanosNow
  s.send first
  s.observe pause
  s.send second
  let gap := (← IO.monoNanosNow) - start
  gaps.modify (·.push gap)
  return inTime gap

private def timedAttempts : Nat := 3

private def checkTimed (e : Env) (slug label : String)
    (body : Fixture → IO.Ref (Array Nat) → IO Bool) : IO Unit := do
  let mut verdict : Option Bool := none
  for attempt in List.range timedAttempts do
    let f ← Fixture.make e s!"{slug}-{attempt + 1}"
    let gaps ← IO.mkRef #[]
    let ok ←
      try
        body f gaps
      catch err =>
        IO.println s!"note: manager {slug}: attempt {attempt + 1}: {err}"
        pure false
    let spans ← gaps.get
    if spans.all inTime then
      unless ok do
        explain f.root slug
      verdict := some ok
      break
    IO.println
        s!"note: manager {slug}: attempt {attempt + 1} wrote the parts of its splits \
        {", ".intercalate (spans.map msText).toList} apart, which the chooser's \
        {Linger.Selector.Shell.escapeMs} ms wait for the rest of a sequence does not cover \
        (`inTime`), and is not judged"
  match verdict with
  | some ok =>
    expect ok label
  | none =>
    IO.println
        s!"note: manager {slug}: the host held a write past the chooser's \
        {Linger.Selector.Shell.escapeMs} ms wait for the rest of a sequence in each of its \
        {timedAttempts} attempts, so none was judged"
    expect false label

private def sequenceCount (out : ByteArray) (seq : List UInt8) : Nat :=
  let text := String.fromUTF8? out |>.getD ""
  let needle := String.fromUTF8? (ByteArray.mk seq.toArray) |>.getD ""
  (text.splitOn needle).length - 1

private def ordered (out : ByteArray) (first second : List UInt8) : Bool :=
  match findBytes out first, findBytes out second with
  | some a, some b => a < b
  | _, _ => false

private def modesRestored (out : ByteArray) (entries : Nat) : Bool :=
  [(modeSet 1049 true, modeSet 1049 false), (modeSet 25 false, modeSet 25 true),
          (modeSet 2004 true, modeSet 2004 false)].all
      (fun (enter, leave) =>
        sequenceCount out enter == entries && sequenceCount out leave == entries &&
          ordered out enter leave) &&
    !hasBytes out (csiNum 3 0x4A)

private def termiosRestored (s : Session) (rc : Nat) : IO Bool := do
  let result ← s.result
  let before ← readText (s.fixture.root / "before")
  let after ← readText (s.fixture.root / "after")
  let ok := result == some rc && !before.isEmpty && before == after
  unless ok do
    IO.eprintln s!"manager: exit {result} (want {rc}); termios before '{before}', after '{after}'"
  return ok

private def restored (s : Session) (rc : Nat) (entries : Nat := 1) : IO Bool := do
  return (← termiosRestored s rc) && modesRestored (← s.output.get) entries

private def lockstep (a b : Vt) (bytes : ByteArray) : Bool :=
  let same (x y : Vt) :=
    (List.range x.rowCount).map x.getRow == (List.range y.rowCount).map y.getRow &&
      x.windowTitle == y.windowTitle
  (bytes.foldl
        (fun (acc : Vt × Vt × Bool) byte =>
          let x := acc.1.step byte
          let y := acc.2.1.step byte
          (x, y, acc.2.2 && same x y))
        (a, b, same a b)).2.2

private def failureRestored (s : Session) (rc : Nat) (error : String) (completedVisits : Nat := 0) :
    IO Bool := do
  unless ← termiosRestored s rc do
    return false
  let out ← s.output.get
  let some position := findText out error | return false
  let entries := sequenceCount out (modeSet 1049 true)
  if entries < completedVisits || entries > completedVisits + 1 then
    return false
  if entries == 0 then
    return !hasText out "\x1b"
  return modesRestored out entries && modesRestored (out.extract 0 position) entries

private def Session.printed (s : Session) (expected : String) (mode : String := "both") : IO Bool :=
  do
  let output ← s.output.get
  let some stop := findText output "\r\r\nMANAGER-EXIT:" | return false
  let commandOutput := output.extract 0 stop
  if mode == "stdin-only" then
    return commandOutput.isEmpty && (← readText (s.fixture.root / "stdout")) == expected
  return commandOutput == (expected.replace "\n" "\r\n").toUTF8

private def attachNormal (f : Fixture) (index : Nat := 1) : IO Bool := do
  let before ← readText (f.root / "before")
  return !before.isEmpty && (← readText (f.root / s!"attach-termios-{index}")) == before &&
      (← readText (f.root / s!"attach-ttys-{index}")) == "true,true"

private def beforeAttach (s : Session) (count : Nat := 1) (entries : Nat := 1) : IO Bool := do
  let out ← s.output.get
  let some position := findText out s!"MANAGER-ATTACH-{count}" | return false
  return modesRestored (out.extract 0 position) entries

private def returned (s : Session) (target : String) (count : Nat := 1) : IO Bool := do
  let marker := s!"MANAGER-ATTACH-{count}"
  unless ← s.until marker do
    return false
  let some position := findText (← s.output.get) marker | return false
  let start := position + marker.utf8ByteSize
  unless ← s.untilAny ["Find or create a session", "linger> \r\n"] start do
    return false
  return ← s.selected target start

private def acceptThenCancel (s : Session) (keys : String := "\r") (visits : Nat := 2) : IO Bool :=
  do
  s.fixture.afterAttach (namesListing ["Fresh", "Later"])
  s.text keys
  unless ← returned s "Fresh" do
    return false
  s.text "\x03"
  let clean ← restored s 130 visits
  return clean && (← beforeAttach s 1 (visits - 1)) && (← attachNormal s.fixture)

private def usageChecks (e : Env) : IO Unit := do
  check e "help"
      "linger --help lists each operation's one command on one line, in table order, then its options, every status and exit code"
      fun f => do
      let (rc, out, err) ← f.piped #[Linger.App.Commands.helpOption]
      IO.FS.writeFile (f.root / "help.txt") out
      let lines := (out.dropEnd 1).toString.splitOn "\n"
      let rows := lines.takeWhile (· != "")
      let footer := lines.dropWhile (· != "")
      return rc == 0 && err.isEmpty && out.endsWith "\n" && rows == Linger.App.Commands.helpLines &&
          rows.map (fun line => (line.splitOn " ").headD "") ==
            Linger.App.Commands.table.map (·.word) &&
          Linger.App.Commands.table.map (·.op) == Linger.App.Commands.Op.all &&
          rows.all
            (fun line =>
              line == line.trimAscii.toString &&
                ((line.splitOn "  ").filter (!·.isEmpty)).length ≥ 2) &&
          footer == Linger.App.cli.helpFooter &&
          has out "--summary" &&
          has out "--read-only" &&
          has out "--history" &&
          !has out "--remote" &&
          !has out "linger import [SAVE]" &&
          !has out "--loop" &&
          !has out "--restore-processes" &&
          !has out "lz"
  check e "version" "linger --version prints the version and the state paths, and nothing else does"
      fun f => do
      let (rc, out, err) ← f.piped #[Linger.App.Commands.versionOption]
      let (extraRc, _, _) ← f.piped #[Linger.App.Commands.versionOption, "extra"]
      return rc == 0 && err.isEmpty && has out s!"linger {Terminal.Mediation.versionNumber}" &&
          has out "sockets: " &&
          has out "state: " &&
          extraRc == 2
  check e "version line"
      "linger --version's first line is what linger is: linger, its version, build and this binary's build, serve and the protocol version serve speaks"
      fun f => do
      let (rc, out, _) ← f.piped #[Linger.App.Commands.versionOption]
      let first := ((out.splitOn "\n").headD "")
      return rc == 0 && first == Linger.App.Commands.versionLine &&
          first ==
            s!"linger {Terminal.Mediation.versionNumber} build {Linger.Session.Build.number} serve {Linger.App.Serve.protocolVersion}"
  check e "uncaught"
      "an error no command catches answers linger's own failure, 125, said as a command says it"
      fun f => do
      let (rc, out, err) ← f.piped #["__work", "nobody", toString closedFd]
      IO.FS.writeFile (f.root / "uncaught-observation") s!"rc={rc} out={out.quote} err={err.quote}"
      let why ←
        match ← (writeAll closedFd (ByteArray.mk #[0])).toBaseIO with
        | .ok () =>
          pure ""
        | .error why =>
          pure why.toString
      return rc == Linger.App.cli.code Linger.App.cli.uncaught && out.isEmpty && !why.isEmpty &&
          err == Linger.App.cli.render { text := why }
  check e "removed"
      "a word no command has, a removed one's included, gets the ordinary usage error and says nothing of what it was"
      fun f => do
      let (_, _, unknown) ← f.piped #["no-such-word"]
      let mut ok := !unknown.isEmpty
      for word in
        ["run", "r", "a", "list", "l", "s", "d", "k", "c", "w", "info", "i", "get", "g", "set",
          "unset", "un", "clear", "cl", "help", "h", "-h", "version", "v", "tmux"] do
        for args in [#[word], #[word, "work"]] do
          let (rc, out, err) ← f.piped args
          appendText (f.root / "removed-observation") s!"{repr args}: {rc} {repr err}\n"
          ok :=
            ok && rc == 2 && out.isEmpty && err == unknown && !has err "removed" &&
              (Linger.App.Commands.lookup word).isNone
      return ok
  check e "ls-named"
      "ls with names lists only those sessions, in the order named, as their porcelain records, a name with only an end record as its ending, and answers notFound for a name no session took"
      fun f => do
      let (oneRc, _, _) ←
        f.piped
            #["start", "named-one", "/bin/sh", "-c",
              "printf '\\033]2;first one\\007'; exec /bin/cat"]
      let (twoRc, _, _) ← f.piped #["start", "named-two", "/bin/cat"]
      let titled ←
        await "named-one's title to be first one" do
            return has (← f.piped #["ls", "--porcelain", "named-one"]).2.1 "\"title\":\"first one\""
      let both := ["named-two", "named-one"]
      let ((rc, out, err), _) ←
        readThrough both (f.piped #["ls", "--porcelain", "named-two", "named-one"])
            (recordsLate both ·.2.1)
      let ((allRc, all, _), _) ←
        readThrough both (f.piped #["ls", "--porcelain"]) (recordsLate both ·.2.1)
      let ((humanRc, human, _), _) ←
        readThrough ["named-one"] (f.piped #["ls", "named-one"]) (rowsLate ["named-one"] ·.2.1)
      let (missingRc, missingOut, missingErr) ← f.piped #["ls", "--porcelain", "named-missing"]
      IO.FS.writeFile (f.root / "named-observation") s!"{rc} {repr out} {repr err}\n{repr human}\n"
      let blocks := listingRecords
      let named := blocks out
      let field := fun (row : List (String × String)) (key : String) => row.lookup key
      let listed := blocks all
      let rowOf := fun (name : String) => listed.find? (field · "name" == some name)
      let same := fun (row : List (String × String)) =>
        match field row "name" >>= rowOf with
        | some full =>
          ["name", "pid", "cmd", "state", "start_dir"].all
            (fun key => field row key == field full key)
        | none => false
      let (killRc, _, _) ← f.piped #["kill", "named-one"]
      let (endedRc, ended, _) ← f.piped #["ls", "--porcelain", "named-one"]
      let (twoKilled, _, _) ← f.piped #["kill", "named-two"]
      let endedRow := records ended
      return oneRc == 0 && twoRc == 0 && titled && rc == 0 && allRc == 0 && err.isEmpty &&
          named.map (field · "name") == [some "named-two", some "named-one"] &&
          named.all same &&
          named.all (field · "state" == some "live") &&
          field (named.getD 0 []) "cmd" == some "/bin/cat" &&
          (field (named.getD 1 []) "cmd").any (·.startsWith "/bin/sh") &&
          field (named.getD 1 []) "title" == some "first one" &&
          (field (named.getD 0 []) "title").isNone &&
          humanRc == 0 &&
          has human "named-one" &&
          has human "first one" &&
          !has human "named-two" &&
          missingRc == 127 &&
          missingOut.isEmpty &&
          has missingErr "no session 'named-missing'" &&
          killRc == 0 &&
          twoKilled == 0 &&
          endedRc == 0 &&
          (listingRecords ended).length == 1 &&
          endedRow.lookup "name" == some "named-one" &&
          (endedRow.lookup "exit").isSome
  check e "usage" "linger rejects unknown commands and conflicting listing options" fun f => do
      let mut ok := true
      for args in
        [#["work"], #["--unknown"], #["--help", "extra"], #["-h", "extra"], #["help", "extra"],
          #["--porcelain"], #["-r"], #["--summary", "work"], #["ls", "--remote"],
          #["ls", "--remote", "host"], #["ls", "work", "-r"], #["ls", "-r", "host", "work"],
          #["ls", "--summary", "work"], #["ls", "work", "--summary"], #["ls", "--unknown"],
          #["select"], #["status"], #["--summary"], #["watch", "work"], #["history", "work"],
          #["hi", "work"], #["run", "work", "true"], #["r", "work"], #["attach", "--unknown"],
          #["attach", "--read-only", "work", "/bin/sh"], #["kill", "-x"],
          #["ls", "work", "--porcelain"], #["ls", "--porcelain", "--porcelain"],
          #["ls", "-r", "host"], #["resize", "work", "080", "24"], #["send", "work", "a", "b"],
          #["start", "--"], #["capture", "--unknown"], #["capture", "--"],
          #["capture", "--history"], #["capture", "--history", "work", "extra"],
          #["capture", "work", "--history"], #["ls", "--summary", "--porcelain"],
          #["ls", "--porcelain", "--summary"], #["ls", "--summary", "-r"],
          #["ls", "-r", "--summary"], #["ls", "--summary", "extra"], #["select", ""],
          #["select", "work"], #["select", "--help"], #["select", "-h"], #["select", "one", "two"],
          #["--loop", ""], #["--loop", "one", "two"], #["import-resurrect"], #["import", ""],
          #["import", "--unknown"], #["import", "--help"], #["import", "-h"], #["import", "-save"],
          #["import", "one", "two"], #["import"], #["export", "save"], #["tmux", "select", ""],
          #["tmux", "select", "-save"], #["tmux", "select", "one", "two"],
          #["tmux", "select", "--unknown"], #["tmux"], #["tmux", "ls"], #["tmux", "export", "save"],
          #["ls", "--resurrect", "extra"], #["ls", "--resurrect", "--porcelain"],
          #["ls", "--porcelain", "--resurrect"], #["ls", "work", "--resurrect"]] do
        let (rc, _, _) ← f.piped args
        appendText (f.root / "usage-results") s!"{repr args}: {rc}\n"
        ok := ok && rc == 2
      return ok
  for (slug, args) in [("loop", #["--loop"]), ("loop-target", #["--loop", "-work@me@dev-a"])] do
    check e s!"removed-{slug}" s!"linger rejects removed loop arguments in a terminal ({slug})"
        fun f =>
        withSession f args fun s => do
          return (← termiosRestored s 2) && !hasBytes (← s.output.get) (modeSet 1049 true)
  check e "select-extra" "linger select rejects extra operands before terminal entry" fun f =>
      withSession f #["select", "extra"] fun s => do
        return (← termiosRestored s 2) && !hasBytes (← s.output.get) (modeSet 1049 true) &&
            !hasText (← s.output.get) "linger>"
  check e "restore-option" "linger rejects process replay options without creating sessions"
      fun f => do
      let saves := f.root / ".tmux" / "resurrect"
      IO.FS.createDirAll saves
      let save := saves / "last"
      IO.FS.writeFile save
          (Linger.Import.Suites.Recipes.paneLine "work" "1" "0" f.root.toString "vim")
      let before ← withLaunchLock (e.out #["ls", "--porcelain"])
      let mut ok := true
      for args in
        [#["tmux", "import", "--restore-processes"],
          #["tmux", "import", "--restore-processes", save.toString],
          #["tmux", "import", save.toString, "--restore-processes"]] do
        let (rc, _, _) ← f.piped args
        appendText (f.root / "usage-results") s!"{repr args}: {rc}\n"
        ok := ok && rc == 2
      return ok && (← withLaunchLock (e.out #["ls", "--porcelain"])) == before
  check e "help-neither" "bare linger prints exactly help without creating state (neither tty)"
      fun f => do
      let state := f.root / "absent"
      let f := { f with env := f.env.push ("LINGER_DIR", some state.toString) }
      let (helpRc, expected, helpErr) ← f.piped #[Linger.App.Commands.helpOption]
      let (rc, out, err) ← f.piped #[]
      IO.FS.writeFile (f.root / "stdout") out
      return helpRc == 0 && !expected.isEmpty && helpErr.isEmpty && rc == 0 && out == expected &&
          err.isEmpty &&
          !(← state.pathExists)
  for mode in ["stdin-only", "stdout-only", "both"] do
    check e s!"help-{mode}"
        s!"bare linger prints exactly help without creating state or changing terminal modes ({mode})"
        fun f => do
        let state := f.root / "absent"
        let f := { f with env := f.env.push ("LINGER_DIR", some state.toString) }
        let (helpRc, expected, helpErr) ← f.piped #[Linger.App.Commands.helpOption]
        withSession f #[]
            (fun s => do
              let clean ← termiosRestored s 0
              return helpRc == 0 && !expected.isEmpty && helpErr.isEmpty && clean &&
                  (← s.printed expected mode) &&
                  !(← state.pathExists))
            mode
  check e "help-sockets" "bare linger help neither probes live sockets nor cleans stale sockets"
      fun f => do
      let f := { f with env := f.env.push ("LINGER_DIR", some f.root.toString) }
      let (helpRc, expected, helpErr) ← f.piped #[Linger.App.Commands.helpOption]
      let stale := f.root / "stale.sock"
      close (← unixListen stale.toString)
      let listener ← unixListen (f.root / "unread.sock").toString
      try
        let (rc, out, err) ← f.piped #[]
        let events ← poll #[listener] #[POLLIN] 0
        let untouched ← stale.pathExists
        IO.FS.writeFile (f.root / "stdout") out
        IO.FS.writeFile (f.root / "socket-observation")
            s!"exit={rc}\nlistener-events={events[0]!}\nstale-preserved={untouched}\n"
        return helpRc == 0 && !expected.isEmpty && helpErr.isEmpty && rc == 0 && out == expected &&
            err.isEmpty &&
            events[0]! == 0 &&
            untouched
      finally
        close listener
  check e "listing-both" "linger ls prints exactly one listing and exits in a terminal" fun f => do
      let (listRc, expected, listErr) ← f.piped #["ls"]
      withSession f #["ls"] fun s => do
          return listRc == 0 && !expected.isEmpty && listErr.isEmpty && (← termiosRestored s 0) &&
              (← s.printed expected)
  check e "select-neither" "linger attach requires both terminal streams (neither tty)" fun f => do
      let state := f.root / "absent"
      let f := { f with env := f.env.push ("LINGER_DIR", some state.toString) }
      let (rc, out, err) ← f.piped #["attach"]
      IO.FS.writeFile (f.root / "stderr") err
      return rc == 1 && out.isEmpty && has err "terminal input and output" && !has err "\x1b" &&
          !(← state.pathExists)
  check e "select-ended" "linger attach -- and attach --read-only -- choose, as attach does"
      fun f => do
      let state := f.root / "absent"
      let f := { f with env := f.env.push ("LINGER_DIR", some state.toString) }
      let mut ok := true
      for args in [#["attach", "--"], #["attach", "--read-only", "--"]] do
        let (rc, out, err) ← f.piped args
        appendText (f.root / "stderr") s!"{repr args}: {rc} {err}\n"
        ok := ok && rc == 1 && out.isEmpty && has err "terminal input and output"
      return ok && !(← state.pathExists)
  check e "fresh-dash" "linger start -- -x refuses a new name that starts with - and starts nothing"
      fun f => do
      let before ← withLaunchLock (e.out #["ls", "--porcelain"])
      let (rc, out, err) ← f.piped #["start", "--", "-x", "/bin/sh"]
      IO.FS.writeFile (f.root / "stderr") err
      return rc == 2 && out.isEmpty && has err "invalid session name" &&
          (← withLaunchLock (e.out #["ls", "--porcelain"])) == before
  for mode in ["stdin-only", "stdout-only"] do
    check e s!"select-{mode}"
        s!"linger attach rejects redirection before listing or terminal entry ({mode})" fun f => do
        let state := f.root / "absent"
        let f := { f with env := f.env.push ("LINGER_DIR", some state.toString) }
        withSession f #["attach"]
            (fun s => do
              let clean ← termiosRestored s 1
              let output ← s.output.get
              return clean && hasText output "terminal input and output" &&
                  !hasText output "linger>" &&
                  !hasText output "\x1b" &&
                  (← readText (f.root / "stdout")).isEmpty &&
                  !(← state.pathExists))
            mode
  check e "tty-select"
      "linger attach keeps invalid input editable without creating state with no linger on PATH"
      fun f => do
      let state := f.root / "state"
      let f := { f with env := f.env.push ("LINGER_DIR", some state.toString) }
      withPrompt f #["attach"] fun s => do
          unless ← s.typeQuery "-invalid name" "-invalid name" do
            return false
          s.text "\r"
          unless ← s.typeQuery "x" "-invalid namex" do
            return false
          let waiting := !(← (f.root / "result").pathExists)
          let noSession := (← state.readDir).isEmpty
          s.text "\x03"
          return waiting && noSession && (← restored s 130)

private def failureChecks (e : Env) : IO Unit := do
  for (slug, listing) in [("empty", ""), ("partial", (namesListing ["Alpha"]))] do
    check e s!"listing-{slug}"
        s!"picker probe preserves initial listing failure status and reports it after restoration ({slug})"
        fun f => do
        f.listing listing 7
        withSession f.picker #[] fun s => do
            let clean ← failureRestored s 7 "linger: could not list sessions (exit 7)"
            return clean && (← f.visits) == listed && !hasText (← s.output.get) "Alpha"
  let invalid :=
    [("empty-name", namesListing [""]), ("null-field", "{\"name\":null}\n"),
      ("extra-field", "{\"extra\":[],\"name\":\"bad\"}\n"), ("duplicate", namesListing ["Alpha"]),
      ("cr", namesListing ["bad\r"]), ("escape", namesListing ["bad\x1b[2J"]),
      ("nul", namesListing ["bad\x00name"])]
  for (slug, bad) in invalid do
    check e s!"bad-{slug}" s!"picker probe rejects the whole malformed listing ({slug})" fun f => do
        f.listing (namesListing ["Alpha"] ++ bad)
        withSession f.picker #[] fun s => do
            let clean ← failureRestored s 1 "picker probe:"
            return clean && (← f.visits) == listed && !hasText (← s.output.get) "Alpha"
  let spelled :=
    [("spaced", "{\"name\": \"Beta\"}\n"), ("unsorted", "{\"pid\":\"1\",\"name\":\"Beta\"}\n"),
      ("crlf", "{\"name\":\"Beta\"}\r\n")]
  for (slug, line) in spelled do
    check e s!"read-{slug}"
        s!"picker probe reads a listing line however its JSON is spelled, and attaches to its session ({slug})"
        fun f => do
        f.listing (namesListing ["Alpha"] ++ line)
        withPrompt f.picker #[] fun s => do
            return (← acceptThenCancel s "\x1b[B\r") && (← f.visits) == attachVisit ["Beta"]
  check e "missing-command"
      "picker probe reports a missing listing executable after terminal restoration" fun f => do
      IO.FS.removeFile f.executable
      withSession f.picker #[] fun s => do
          let clean ←
            match ← s.result with
            | some 1 =>
              failureRestored s 1 "picker probe:"
            | some 255 =>
              failureRestored s 255 "could not execute external process"
            | _ =>
              pure false
          return clean && (← f.visits).isEmpty
  check e "missing-attach"
      "picker probe restores the terminal when the attach executable disappears" fun f =>
      withPrompt f.picker #[] fun s => do
        IO.FS.removeFile f.executable
        s.text "\r"
        let rc ← s.result
        let clean ←
          match rc with
          | some 1 =>
            failureRestored s 1 "picker probe:" 1
          | some 255 =>
            failureRestored s 255 "linger: could not list sessions (exit 255)" 1
          | _ =>
            pure false
        let out ← s.output.get
        let firstError :=
          if rc == some 1 then "picker probe:" else "could not execute external process"
        let some position := findText out firstError | return false
        return clean && modesRestored (out.extract 0 position) 1 && (← f.visits) == listed
  check e "readonly-output"
      "picker probe restores termios when opening and closing screen writes both fail" fun f =>
      withSession f.picker #[]
        (fun s => do
          let clean ← failureRestored s 1 "picker probe:"
          let visits ← f.visits
          return clean && (visits.isEmpty || visits == listed) &&
              !hasBytes (← s.output.get) (modeSet 1049 true))
        "readonly-output"

private def selectionChecks (e : Env) : IO Unit := do
  for (slug, target) in
    [("remote", "work@me@dev-a"), ("leading", "-leading+name"),
      ("shell-text", "work@host with 'spaces' $TERM")] do
    check e s!"exact-{slug}"
        s!"picker probe attaches the original target as one argument ({target})" fun f => do
        f.listing (namesListing [target])
        withPrompt f.picker #[] fun s => do
            let shown ← s.until target
            let clean ← acceptThenCancel s
            return shown && clean && (← f.visits) == attachVisit [target]
  let moves :=
    [("down", "\x1b[B", "Beta"), ("up", "\x1b[B\x1b[B\x1b[A", "Beta"), ("ctrl-n", "\x0e", "Beta"),
      ("ctrl-p", "\x0e\x0e\x10", "Beta"), ("end", "\x1b[F", "main"),
      ("home", "\x1b[F\x1b[H", "Alpha")]
  for (slug, keys, target) in moves do
    check e slug s!"picker probe navigation selects the expected row ({slug})" fun f =>
        withPrompt f.picker #[] fun s => do
          return (← acceptThenCancel s (keys ++ "\r")) && (← f.visits) == attachVisit [target]
  for (slug, up, down) in
    [("cycle-arrows", "\x1b[A", "\x1b[B"), ("cycle-ctrl", "\x10", "\x0e"),
      ("cycle-tab", "\x10", "\t")] do
    check e slug
        s!"picker probe up from the first row selects the last, and down from the last the first ({slug})"
        fun f =>
        withPrompt f.picker #[] fun s => do
          let start ← s.mark
          s.text up
          unless ← s.selected "+ Create main" start do
            return false
          let next ← s.mark
          s.text down
          unless ← s.selected "Alpha" next do
            return false
          return (← acceptThenCancel s) && (← f.visits) == attachVisit ["Alpha"]
  check e "keystroke-rows"
      "picker probe repaints only the rows a move changes, in place, and clears nothing" fun f =>
      withPrompt f.picker #[] fun s => do
        let (cols, _) ← winsizeGet s.client.fd
        let mut sizes : List Nat := []
        let mut cleared := false
        for (keys, target) in [("\x1b[B", "Beta"), ("\x1b[B", "Gamma"), ("\x1b[A", "Beta")] do
          let start ← s.mark
          s.text keys
          unless ← s.selected target start do
            return false
          let out ← s.output.get
          let written := out.extract start out.size
          sizes := sizes ++ [written.size]
          cleared := cleared || hasBytes written (csiNum 2 0x4A)
        appendText (f.root / "keystroke-observation")
            s!"bytes per keystroke {sizes}, cleared {cleared}, columns {cols}\n"
        let near := sizes.all fun n => 0 < n && n ≤ 2 * (cols.toNat + 48)
        let moved ← s.selected "Beta"
        return !cleared && near && moved && (← acceptThenCancel s) &&
            (← f.visits) == attachVisit ["Beta"]

private def queryChecks (e : Env) : IO Unit := do
  check e "letters-apart"
      "picker probe filtering ignores case, finds letters apart where a space is typed and is stable"
      fun f => do
      f.listing (namesListing ["Prefix", "Work", "weak"])
      withPrompt f.picker #[] fun s => do
          unless ← s.typeQuery "W K" "W K" do
            return false
          return (← acceptThenCancel s "\x0e\r") && (← f.visits) == attachVisit ["weak"]
  for (slug, erase) in [("del", "\x7f"), ("backspace", "\x08")] do
    check e slug s!"picker probe query deletion works ({slug})" fun f =>
        withPrompt f.picker #[] fun s => do
          unless ← s.typeQuery "Bx" "Bx" do
            return false
          unless ← s.typeQuery erase "B" do
            return false
          return (← acceptThenCancel s) && (← f.visits) == attachVisit ["Beta"]
  check e "clear" "picker probe Ctrl-U clears the whole query" fun f =>
      withPrompt f.picker #[] fun s => do
        unless ← s.typeQuery "unmatched" "unmatched" do
          return false
        unless ← s.typeQuery "\x15Gamma" "Gamma" do
          return false
        return (← acceptThenCancel s) && (← f.visits) == attachVisit ["Gamma"]
  for (slug, listing, query, target) in
    [("no-match", (namesListing ["Alpha"]), "new-session", "new-session"),
      ("empty-list", "", "", "main"), ("create-leading", "", "-leading+name", "-leading+name"),
      ("create-remote", "", "work@me@dev-a", "work@me@dev-a"),
      ("create-shell-text", "", "work@host with 'spaces' $TERM", "work@host with 'spaces' $TERM"),
      ("create-unicode-host", "", "work@界é", "work@界é"),
      ("create-max-name", "", String.ofList (List.replicate Linger.Target.Name.maxLen 'n'),
        String.ofList (List.replicate Linger.Target.Name.maxLen 'n'))] do
    check e slug
        s!"picker probe visibly creates the exact target through a restored attach child ({slug})"
        fun f => do
        f.listing listing
        withPrompt f.picker #[]
            (fun s => do
              let start ← s.mark
              if !query.isEmpty then
                unless ← s.typeQuery query query do
                  return false
              let shown ← s.selected s!"+ Create {target}" (if query.isEmpty then 0 else start)
              let clean ← acceptThenCancel s
              return shown && clean && (← f.visits) == attachVisit [target])
            "both" (UInt32.ofNat (Linger.Target.Name.maxLen + 40)) 12
  for create in [false, true] do
    let slug := if create then "prefix-create" else "prefix-existing"
    check e slug
        s!"picker probe lists existing prefix matches first and attaches only the highlighted row ({slug})"
        fun f => do
        f.listing (namesListing ["workshop", "workbench", "Other"])
        withPrompt f.picker #[] fun s => do
            unless ← s.typeQuery "work" "work" do
              return false
            let vt := (Vt.init 80 12).feedBytes (← s.output.get)
            let orderedRows :=
              rowText vt 4 == "  ▸   ? workshop  (busy)" &&
                rowText vt 5 == "      ? workbench (busy)" &&
                rowText vt 6 == "    + Create work"
            if create then
              let next ← s.mark
              s.text "\x1b[F"
              unless ← s.selected "+ Create work" next do
                return false
            let row := if create then "+ Create work" else "workshop"
            let away ← s.mark
            s.text (if create then "\x1b[A" else "\x1b[B")
            unless ← s.selected "workbench" away do
              return false
            let back ← s.mark
            s.text (if create then "\x1b[B" else "\x1b[A")
            unless ← s.selected row back do
              return false
            unless ← s.idle do
              return false
            let noAttach := (← f.visits) == listed
            let target := if create then "work" else "workshop"
            let clean ← acceptThenCancel s
            return orderedRows && noAttach && clean && (← f.visits) == attachVisit [target]
  for (slug, listing, query, absent, target) in
    [("exact-suppression", (namesListing ["Alpha", "Alphabet"]), "Alpha", "Alpha", "Alphabet"),
      ("default-suppression", (namesListing ["main", "Other"]), "", "main", "Other")] do
    check e slug s!"picker probe suppresses creation for exact snapshot members ({slug})" fun f =>
        do
        f.listing listing
        withPrompt f.picker #[] fun s => do
            if !query.isEmpty then
              unless ← s.typeQuery query query do
                return false
            let output ← s.output.get
            let screen := ByteArray.mk (screenText ((Vt.init 80 12).feedBytes output)).toArray
            let suppressed := !hasText screen s!"Create {absent}"
            let clean ← acceptThenCancel s "\x1b[F\r"
            return suppressed && clean && (← f.visits) == attachVisit [target]

private def creationChecks (e : Env) : IO Unit := do
  check e "case-distinct"
      "picker probe permits explicit case-distinct creation beside a folded existing match" fun f =>
      do
      f.listing (namesListing ["Alpha"])
      withPrompt f.picker #[] fun s => do
          unless ← s.typeQuery "alpha" "alpha" do
            return false
          let vt := (Vt.init 80 12).feedBytes (← s.output.get)
          let shown :=
            rowText vt 4 == "  ▸   ? Alpha (busy)" && rowText vt 5 == "    + Create alpha"
          let clean ← acceptThenCancel s "\x1b[F\r"
          return shown && clean && (← f.visits) == attachVisit ["alpha"]
  check e "edit-create"
      "picker probe editing a highlighted creation row resets to the first existing match" fun f =>
      withPrompt f.picker #[] fun s => do
        unless ← s.typeQuery "Al" "Al" do
          return false
        let start ← s.mark
        s.text "\x1b[F"
        unless ← s.selected "+ Create Al" start do
          return false
        let next ← s.mark
        unless ← s.typeQuery "\x7f" "A" do
          return false
        let reset ← s.selected "Alpha" next
        unless ← s.idle do
          return false
        let noAttach := (← f.visits) == listed
        let clean ← acceptThenCancel s
        return reset && noAttach && clean && (← f.visits) == attachVisit ["Alpha"]
  let overlong := String.ofList (List.replicate (Linger.Target.Name.maxBytes / 3 + 1) '€')
  for (slug, query) in
    [("leading-option", "-a b"), ("blank", "   "), ("option-unicode", "-界 x"),
      ("blank-remote", "   @host"), ("empty-host", "work@"), ("empty-local", "@host"),
      ("overlong", overlong), ("overlong-remote", overlong ++ "@host")] do
    check e s!"invalid-create-{slug}"
        s!"picker probe a query no session can be created from has no row for it, Enter does \
          nothing where no session is listed, and it remains editable ({slug})"
        fun f => do
        if slug == "blank" then
          f.listing ""
        withPrompt f.picker #[]
            (fun s => do
              unless ← s.typeQuery query query do
                return false
              s.text "\r"
              unless ← s.typeQuery "x" (query ++ "x") do
                return false
              unless ← s.typeQuery "\x7f" query do
                return false
              unless ← s.idle do
                return false
              let vt := (Vt.init 80 12).feedBytes (← s.output.get)
              let noChoice := !hasText (ByteArray.mk (screenText vt).toArray) "Create "
              let waiting := !(← (f.root / "result").pathExists)
              let noAttach := (← f.visits) == listed
              unless ← s.typeQuery "\x15Beta" "Beta" do
                return false
              let clean ← acceptThenCancel s
              return noChoice && waiting && noAttach && clean &&
                  (← f.visits) == attachVisit ["Beta"])
            "both" (UInt32.ofNat (Linger.Target.Name.maxLen + 40)) 12

private def inputChecks (e : Env) : IO Unit := do
  for (slug, key) in [("ctrl-c", "\x03"), ("ctrl-d", "\x15\x04"), ("escape", "\x1b")] do
    check e slug s!"picker probe cancellation restores termios and display modes ({slug})" fun f =>
        withPrompt f.picker #[] fun s => do
          unless ← s.typeQuery "new-session" "new-session" do
            return false
          s.text key
          return (← restored s 130) && (← f.visits) == listed
  check e "ctrl-d-query"
      "picker Ctrl-D after a query deletes nothing and keeps the chooser open with its query and highlight, unrepainted"
      fun f => do
      f.listing (namesListing ["Beta", "Bravo"])
      withPrompt f.picker #[] fun s => do
          unless ← s.typeQuery "B" "B" do
            return false
          let selection ← s.mark
          s.text "\x0e"
          unless ← s.selected "Bravo" selection do
            return false
          let start ← s.mark
          s.text "\x04"
          s.text "\x10"
          let moved ← s.selected "Beta" start
          unless ← s.idle do
            return false
          let quiet ← s.paintedOnly start
          let waiting := !(← (f.root / "result").pathExists)
          let vt := (Vt.init 80 12).feedBytes (← s.output.get)
          let screen := String.fromUTF8! (ByteArray.mk (screenText vt).toArray)
          IO.FS.writeFile (f.root / "ctrl-d-observation")
              s!"moved={moved}\nquiet={quiet}\nwaiting={waiting}\n"
          s.text "\x03"
          return moved && quiet && waiting && has screen "  › B 2" && has screen "  ▸   ? Beta" &&
              (← restored s 130) &&
              (← f.visits) == listed
  for (slug, sig) in [("sigterm", (15 : UInt32)), ("sighup", 1), ("sigint", 2)] do
    check e slug
        s!"a signal to the picker restores termios and display modes and answers {128 + sig} \
          ({slug})"
        fun f =>
        withPrompt f.picker #[] fun s => do
          unless ← f.signal (← numberFile (f.root / "manager-pid")) sig do
            return false
          return ← restored s (128 + sig.toNat)
  checkTimed e "split-arrow" "picker probe decodes an arrow split between reads" fun f gaps => do
      f.listing (namesListing ["Alpha", "Gamma", "Beta"])
      withPrompt f.picker #[] fun s => do
          unless ← s.split gaps "\x1b[".toUTF8 "B".toUTF8 do
            return false
          return (← acceptThenCancel s) && (← f.visits) == attachVisit ["Gamma"]
  checkTimed e "split-utf8" "picker probe retains split UTF-8 query characters" fun f gaps => do
      let target := "work@界é"
      f.listing (namesListing ["other", target])
      withPrompt f.picker #[] fun s => do
          let start ← s.mark
          unless ← s.split gaps (ByteArray.mk #[0xE7]) (ByteArray.mk #[0x95, 0x8C]) do
            return false
          unless ← s.prompt "界" start do
            return false
          let next ← s.mark
          unless ← s.split gaps (ByteArray.mk #[0xC3]) (ByteArray.mk #[0xA9]) do
            return false
          unless ← s.prompt "界é" next do
            return false
          return (← acceptThenCancel s) && (← f.visits) == attachVisit [target]
  check e "paste"
      "picker probe paste survives idle, suppresses newlines and handles a split end marker"
      fun f => do
      f.listing (namesListing ["alphabeta", "other"])
      withPrompt f.picker #[] fun s => do
          unless ← s.typeQuery "\x1b[200~alpha" "alpha" do
            return false
          s.observe (Linger.Selector.Shell.escapeMs + 200)
          unless ← s.typeQuery "\r\nbeta" "alphabeta" do
            return false
          unless ← s.idle do
            return false
          let waiting := !(← (f.root / "result").pathExists)
          let noAttach := (← f.visits) == listed
          s.text "\x1b[20"
          s.observe (Linger.Selector.Shell.escapeMs + 200)
          s.text "1~"
          unless ← s.typeQuery "\x15BETA" "BETA" do
            s.text "\x1b[201~"
            return false
          return waiting && noAttach && (← acceptThenCancel s) &&
              (← f.visits) == attachVisit ["alphabeta"]
  check e "invalid-control-paste"
      "picker probe pasted controls cannot create, refresh or cancel an invalid query" fun f =>
      withPrompt f.picker #[] fun s => do
        let start ← s.mark
        unless ← s.typeQuery "-bad " "-bad " do
          return false
        s.text "\x1b[200~\x00\x07\x7f\u0085\r\n\x03\x04\x0c\x12\x1b[201~"
        s.text "\r"
        unless ← s.typeQuery "x" "-bad x" do
          return false
        unless ← s.idle do
          return false
        let output ← s.output.get
        let frame := output.extract start output.size
        let screen := ByteArray.mk (screenText ((Vt.init 80 12).feedBytes output)).toArray
        let noRow := !hasText screen "Create "
        let echoed := hasText frame "\u0085"
        let refreshed := hasBytes frame fullFrame
        let waiting := !(← (f.root / "result").pathExists)
        let noCommand := (← f.visits) == listed
        IO.FS.writeFile (f.root / "paste-observation")
            s!"no-row={noRow}\nechoed={echoed}\nrefreshed={refreshed}\nwaiting={waiting}\n\
              no-command={noCommand}\n"
        unless ← s.typeQuery "\x15Beta" "Beta" do
          return false
        let clean ← acceptThenCancel s
        return noRow && !echoed && !refreshed && waiting && noCommand && clean &&
            (← f.visits) == attachVisit ["Beta"]

private def lastColumnBlank (vt : Vt) : Bool :=
  (List.range vt.rowCount).all fun row =>
    let cell := vt.getCell (vt.colCount - 1) row
    cell.base == ' ' && cell.width == 1 && cell.marks.isEmpty

private def underlined (vt : Vt) (row : Nat) : List Nat :=
  (List.range vt.colCount).filter fun col => (vt.getCell col row).pen.underline

private def Session.drain (s : Session) : IO Unit := do
  let fds := #[s.client.fd]
  for _ in [0:64] do
    let events ← poll fds #[POLLIN] 0
    if events[0]! &&& (POLLIN ||| POLLERR ||| POLLHUP) == 0 then
      return
    match ← read s.client.fd 65536 with
    | none =>
      return
    | some bytes =>
      if bytes.isEmpty then
        return
      s.output.modify (· ++ bytes)

private def Session.capture (s : Session) (name : String) (cols : Nat := 80) (rows : Nat := 12) :
    IO Vt := do
  s.drain
  let output ← s.output.get
  let vt := (Vt.init cols rows).feedBytes output
  IO.FS.writeBinFile (s.fixture.root / s!"{name}.bin") output
  IO.FS.writeBinFile (s.fixture.root / s!"{name}.txt") (ByteArray.mk (screenText vt).toArray)
  return vt

private def statusChecks (e : Env) : IO Unit := do
  let xterm := some "xterm-256color"
  for (slug, noColor, term, colored) in
    [("status-colors", none, xterm, true), ("status-no-color-empty", some "", xterm, true),
      ("status-no-color-set", some "1", xterm, false), ("status-term-unset", none, none, true),
      ("status-term-empty", none, some "", true)] do
    check e slug
        s!"picker shares listing rows and keeps match underline independent of selection and status ({slug})"
        fun f => do
        let statuses : List Linger.Display.Status.Status :=
          [⟨.asked, .working⟩, ⟨.none, .working⟩, ⟨.unread, .idle⟩, ⟨.unread, .exitedOk⟩,
            ⟨.unread, .exitedBad⟩, ⟨.none, .idle⟩, ⟨.none, .resumable⟩, ⟨.none, .unknown⟩,
            ⟨.none, .errored⟩, ⟨.none, .paused⟩]
        let fields :=
          statuses.zipIdx |>.map fun (status, index) =>
            [("name", s!"case{index}")] ++ Linger.Display.Listing.statusFields status ++
              [("cmd", "editor"), ("pid", "123"), ("label.project", "demo"), ("clients", "2")]
        f.listing (jsonListing fields)
        f.colorEnv noColor term
        let expectedColors : List Terminal.Vt.Color :=
          [.idx 6, .idx 6, .default, .idx 2, .idx 1, .default, .default, .idx 3, .idx 1, .default]
        let shown :=
          Linger.Display.View.sort (fun (_, status, _) => status)
            ((fields.zip statuses).zip expectedColors |>.map fun ((info, status), color) =>
              (info, status, color))
        withPrompt f.picker #[]
            (fun s => do
              let vt ← s.capture slug 100 20
              let rowsMatch := fun (frame : Vt) =>
                shown.zipIdx |>.all fun ((info, status, color), index) =>
                  let marked := frame.getCell 4 (4 + index)
                  let badge := frame.getCell 6 (4 + index)
                  let name := frame.getCell 8 (4 + index)
                  let expected :=
                    String.fromUTF8!
                      (ByteArray.mk
                        (Linger.Display.Listing.humanRow (Linger.Display.Listing.layoutOf fields)
                            info).toArray)
                  rowText frame (4 + index) ==
                      (if index == 0 then "  ▸ " else "    ") ++ expected &&
                    badge.pen.fg == (if colored then color else .default) &&
                    badge.pen.dim ==
                      (status.state == .idle || status.state == .paused ||
                        status.state == .resumable) &&
                    marked.pen.fg ==
                      (if colored && status.attention != .none then .idx 3 else .default) &&
                    (List.range (4 + expected.length)).all
                      (fun col => (frame.getCell col (4 + index)).pen.reverse == (index == 0)) &&
                    name.pen.fg == .default &&
                    !name.pen.dim
              let plain := (List.range vt.rowCount).all fun row => (underlined vt row).isEmpty
              unless ← s.typeQuery "CA" "CA" do
                return false
              let matched ← s.capture "status-matched" 100 20
              let emphasis :=
                (List.range matched.rowCount).all fun row =>
                  underlined matched row ==
                    if 4 ≤ row && row < 4 + fields.length then [8, 9] else []
              IO.FS.writeFile (f.root / "match-observation")
                  s!"plain-rows={rowsMatch vt}\nempty-query-unmarked={plain}\nmatched-rows={rowsMatch matched}\nunderlined-columns={repr ((List.range matched.rowCount).map (underlined matched))}\nexpected-session-columns=[8, 9]\n"
              let output ← s.output.get
              let onlyAnsi := !hasText output "[38;" && !hasText output "[48;"
              s.text "\x03"
              let clean ← restored s 130
              return rowsMatch vt && plain && rowsMatch matched && emphasis && onlyAnsi && clean &&
                  hasBytes output (Terminal.Title.ansi "linger") &&
                  hasBytes (← s.output.get) (Terminal.Title.ansi ""))
            "both" 100 20
  check e "status-metadata-refresh"
      "picker redraws changed metadata with unchanged names and preserves query, target and all details"
      fun f => do
      f.listing
          (jsonListing
            [[("name", "beta"), ("status", "working"), ("cmd", "other")],
              [("name", "alpha"), ("status", "idle"), ("cmd", "sh"), ("pid", "1"), ("fg", "old"),
                ("fgpid", "7"), ("description", "before"), ("clients", "1")]])
      withPrompt f.picker #[] fun s => do
          unless ← s.typeQuery "a" "a" do
            return false
          let before ← s.capture "metadata-before"
          let start ← s.mark
          f.listing
              (jsonListing
                [[("name", "beta"), ("status", "working"), ("cmd", "other")],
                  [("name", "alpha"), ("status", "exited-bad"), ("cmd", "sh"), ("pid", "2"),
                    ("fg", "new"), ("fgpid", "8"), ("description", "after"), ("clients", "3")]])
          unless ← s.until "after   new" start do
            return false
          let after ← s.capture "metadata-after"
          let changed :=
            rowText before 4 == "  ▸   ⣷ beta          other" &&
              rowText before 5 == "      ⣀ alpha before  old    +1" &&
              rowText after 4 == "  ▸   ⣷ beta          other" &&
              rowText after 5 == "      ✗ alpha after   new    +3" &&
              rowText after 2 == "  › a 2" &&
              (after.getCell 6 5).pen.fg == .idx 1 &&
              (after.getCell 8 4).pen.reverse
          return changed && (← acceptThenCancel s) && (← f.visits) == attachVisit ["beta"]
  check e "status-control-text"
      "picker keeps hostile metadata out of terminal controls while retaining ordinary details"
      fun f => do
      f.listing
          (jsonListing
            [[("name", "alpha"), ("status", "working"), ("cmd", "vi\x1b[31m\u009b31m"),
                ("description", "ok\x07"), ("clients", "2")],
              [("name", "beta")]])
      withPrompt f.picker #[] fun s => do
          let vt ← s.capture "metadata-controls"
          let row := rowText vt 4
          let output ← s.output.get
          let safe :=
            has row "vi�[31m�31m" && has row "ok�" && !hasText output "\u009b" &&
              !hasText output "vi\x1b" &&
              (vt.getCell 8 4).pen.fg == .default &&
              rowText vt 5 == "      ? beta  (busy)"
          s.text "\x03"
          return safe && (← restored s 130)

private def nameAt (vt : Vt) (row : Nat) : String :=
  String.ofList (((rowText vt row).toList.drop 8).takeWhile (· != ' '))

private def searchChecks (e : Env) : IO Unit := do
  check e "search-row"
      "picker finds sessions by title, program and folder after those it finds by name, and underlines what it found"
      fun f => do
      f.listing
          (jsonListing
            [[("name", "alpha"), ("status", "idle"), ("description", "fix the parser"),
                ("fg", "zsh")],
              [("name", "beta"), ("status", "idle"), ("fg", "parsed"), ("fgdir", "/srv/web")],
              [("name", "gamma"), ("status", "idle"), ("fg", "nvim"), ("fgdir", "/srv/parsers")],
              [("name", "other"), ("status", "idle"), ("fg", "zsh")],
              [("name", "parse"), ("status", "idle"), ("fg", "zsh")]])
      withPrompt f.picker #[] fun s => do
          unless ← s.typeQuery "PARS" "PARS" do
            return false
          let vt ← s.capture "search-row"
          let rows := [4, 5, 6, 7]
          let ordered :=
            rowText vt 2 == "  › PARS 4" &&
              rows.map (nameAt vt) == ["parse", "alpha", "beta", "gamma"] &&
              rowText vt 8 == "    + Create PARS"
          let marked :=
            rows.all fun row =>
              String.ofList ((underlined vt row).map fun col => (vt.getCell col row).base) == "pars"
          unless ← s.typeQuery "\x15nvim srv" "nvim srv" do
            return false
          return ordered && marked && (← acceptThenCancel s) &&
              (← f.visits) == attachVisit ["gamma"]
  for (slug, keys, target) in [("create", "\r", "vera2"), ("attach", "\x0e\r", "vera")] do
    check e s!"search-near-{slug}"
        s!"picker shows the nearest sessions below the creation row when none holds the query ({slug})"
        fun f => do
        f.listing (namesListing ["vera", "loci"])
        withPrompt f.picker #[] fun s => do
            unless ← s.typeQuery "vera2" "vera2" do
              return false
            let vt ← s.capture "search-near"
            let shown :=
              rowText vt 2 == "  › vera2 0" && rowText vt 4 == "  ▸ + Create vera2" &&
                rowText vt 5 == "      ? vera (busy)" &&
                rowText vt 6 == ""
            return shown && (← acceptThenCancel s keys) && (← f.visits) == attachVisit [target]
  for (slug, query, target) in [("exact", "work", "work"), ("case", "WORK", "Work")] do
    check e s!"search-{slug}-first"
        s!"picker puts the session whose name is the query first ({slug})" fun f => do
        f.listing (namesListing ["workshop", "homework", "Work", "work"])
        withPrompt f.picker #[] fun s => do
            unless ← s.typeQuery query query do
              return false
            let vt ← s.capture "search-exact-first"
            let first := nameAt vt 4 == target && [6, 7].map (nameAt vt) == ["workshop", "homework"]
            return first && (← acceptThenCancel s) && (← f.visits) == attachVisit [target]
  check e "search-marks"
      "picker underlines the first of the shortest finds in the exact target and clears it with the query"
      fun f => do
      let fields :=
        [("name", "axab"), ("status", "idle"), ("attention", "unread"), ("cmd", "ab"),
          ("pid", "123"), ("label.project", "ab"), ("clients", "2")]
      f.listing (jsonListing [fields])
      withPrompt f.picker #[] fun s => do
          unless ← s.typeQuery "AB" "AB" do
            return false
          let matched ← s.capture "competing-match"
          let expected :=
            "  ▸ " ++
              String.fromUTF8!
                (ByteArray.mk
                  (Linger.Display.Listing.humanRow (Linger.Display.Listing.layoutOf [fields])
                      fields).toArray)
          let positions :=
            (List.range matched.rowCount).all fun row =>
              underlined matched row == if row == 4 then [10, 11] else []
          let spelling := rowText matched 4 == expected && rowText matched 5 == "    + Create AB"
          unless ← s.typeQuery "\x15" "" do
            return false
          let cleared ← s.capture "cleared-match"
          let empty :=
            rowText cleared 4 == expected &&
              (List.range cleared.rowCount).all fun row => (underlined cleared row).isEmpty
          IO.FS.writeFile (f.root / "match-observation")
              s!"exact-row-and-create-label={spelling}\nunderlined-columns={repr (underlined matched 4)}\nexpected-columns=[8, 9]\nonly-target-matches-underlined={positions}\nempty-query-cleared={empty}\n"
          s.text "\x03"
          return spelling && positions && empty && (← restored s 130)
  check e "search-order"
      "picker keeps listing order among the names it finds and attaches the selected original target"
      fun f => do
      let targets := ["a---b", "axab", "ab-z"]
      let fields := targets.map fun target => [("name", target)]
      f.listing (namesListing targets)
      withPrompt f.picker #[] fun s => do
          unless ← s.typeQuery "a b" "a b" do
            return false
          let vt ← s.capture "original-order"
          let ordered :=
            fields.zipIdx |>.all fun (info, index) =>
              rowText vt (4 + index) ==
                (if index == 0 then "  ▸ " else "    ") ++
                  String.fromUTF8!
                    (ByteArray.mk
                      (Linger.Display.Listing.humanRow (Linger.Display.Listing.layoutOf fields)
                          info).toArray)
          let start ← s.mark
          s.text "\x0e"
          unless ← s.selected "axab" start do
            return false
          let clean ← acceptThenCancel s
          return ordered && clean && (← f.visits) == attachVisit ["axab"]
  check e "search-unicode"
      "picker highlights accent-only and wide matches, clips whole cells, and attaches the untruncated target"
      fun f => do
      let target := "work@e\u0301界éZ"
      f.listing (namesListing [target])
      withPrompt f.picker #[] fun s => do
          unless ← s.typeQuery "界é" "界é" do
            return false
          let wide ← s.capture "wide-match"
          let scalarPositions :=
            underlined wide 4 == [14, 15, 16] && (wide.getCell 13 4).base == 'e' &&
              (wide.getCell 13 4).marks == ['\u0301'] &&
              (wide.getCell 14 4).base == '界' &&
              (wide.getCell 14 4).width == 2 &&
              (wide.getCell 15 4).width == 0 &&
              (wide.getCell 16 4).base == 'é' &&
              (wide.getCell 17 4).base == 'Z'
          unless ← s.typeQuery "\x15\u0301" "\u0301" do
            return false
          let accent ← s.capture "accent-only-match"
          let accentVisible :=
            rowText accent 4 == rowText wide 4 && (accent.getCell 13 4).base == 'e' &&
              (accent.getCell 13 4).marks == ['\u0301'] &&
              (List.range accent.rowCount).all fun row =>
                underlined accent row == if row == 4 then [13] else []
          let accentStyles :=
            (List.range accent.colCount).all fun col =>
              { (accent.getCell col 4).pen with underline := false } ==
                { (wide.getCell col 4).pen with underline := false }
          unless ← s.typeQuery "\x15" "" do
            return false
          let cleared ← s.capture "accent-cleared"
          let clears :=
            rowText cleared 4 == rowText wide 4 &&
              (List.range cleared.rowCount).all fun row => (underlined cleared row).isEmpty
          unless ← s.typeQuery "\x15e\u0301界" "e\u0301界" do
            return false
          let combining ← s.capture "combining-match"
          let cluster :=
            underlined combining 4 == [13, 14, 15] && (combining.getCell 13 4).marks == ['\u0301']
          let start ← s.mark
          s.client.resize 16 4
          unless ← s.untilRow "  ▸   ? work@e\u0301" start do
            return false
          let clipped ← s.capture "clipped-wide-match" 16 4
          let narrow :=
            rowText clipped 1 == "  ▸   ? work@e\u0301" && underlined clipped 1 == [13] &&
              (clipped.getCell 13 1).marks == ['\u0301'] &&
              (clipped.getCell 14 1).base == ' ' &&
              (clipped.getCell 14 1).width == 1 &&
              lastColumnBlank clipped
          unless ← s.typeQuery "\x15\u0301" "\u0301" do
            return false
          let accentClipped ← s.capture "accent-only-clipped" 16 4
          let accentNarrow :=
            rowText accentClipped 1 == rowText clipped 1 &&
              accentClipped.getCell 13 1 == clipped.getCell 13 1 &&
              (List.range accentClipped.rowCount).all
                (fun row => underlined accentClipped row == if row == 1 then [13] else []) &&
              lastColumnBlank accentClipped
          unless ← s.typeQuery "\x15e\u0301界" "e\u0301界" do
            return false
          let start ← s.mark
          s.client.resize 18 4
          unless ← s.untilRow "  ▸   ? work@e\u0301界é" start do
            return false
          let fitted ← s.capture "fitted-wide-match" 18 4
          let fits :=
            rowText fitted 1 == "  ▸   ? work@e\u0301界é" && underlined fitted 1 == [13, 14, 15] &&
              (fitted.getCell 14 1).width == 2 &&
              (fitted.getCell 15 1).width == 0 &&
              lastColumnBlank fitted
          IO.FS.writeFile (f.root / "match-observation")
              s!"wide-columns={repr (underlined wide 4)} expected=[12, 13, 14]\nscalar-positions={scalarPositions}\naccent-only-columns={repr (underlined accent 4)} expected=[11]\naccent-only-visible={accentVisible}\naccent-selection-status-styles={accentStyles}\naccent-cleared={clears}\ncombining-columns={repr (underlined combining 4)} expected=[11, 12, 13]\ncluster={cluster}\nclipped-columns={repr (underlined clipped 1)} expected=[11]\nwhole-cell-clipping={narrow}\naccent-clipped-columns={repr (underlined accentClipped 1)} expected=[11]\naccent-clipped-visible={accentNarrow}\nfitted-columns={repr (underlined fitted 1)} expected=[11, 12, 13]\nwhole-wide-cell={fits}\n"
          let start ← s.mark
          s.client.resize 80 12
          unless ← s.prompt "e\u0301界" start do
            return false
          let clean ← acceptThenCancel s
          return scalarPositions && accentVisible && accentStyles && clears && cluster && narrow &&
              accentNarrow &&
              fits &&
              clean &&
              (← f.visits) == attachVisit [target]

private def displayChecks (e : Env) : IO Unit := do
  check e "normal-frame"
      "picker normal frame has the spaced title, dim placeholder, exact rows and the keys' help, Ctrl-L's included"
      fun f =>
      withPrompt f.picker #[] fun s => do
        let vt ← s.capture "normal-frame"
        let footer := (List.range vt.rowCount).find? fun row => has (rowText vt row) "↵ attach"
        let layout :=
          (rowText vt 0).trimAscii.toString ==
              String.intercalate " · "
                (Linger.Display.View.headerParts [] [default, default, default]) &&
            rowText vt 1 == "" &&
            rowText vt 2 == "  › Find or create a session" &&
            rowText vt 3 == "" &&
            rowText vt 4 == "  ▸   ? Alpha (busy)" &&
            rowText vt 5 == "      ? Beta  (busy)" &&
            rowText vt 6 == "      ? Gamma (busy)" &&
            rowText vt 7 == "    + Create main" &&
            (vt.getCell 4 2).pen.dim &&
            (vt.getCell 2 4).pen.reverse &&
            (vt.getCell 4 4).pen.reverse &&
            !(vt.getCell 4 5).pen.reverse &&
            !(vt.getCell 2 0).pen.bold &&
            lastColumnBlank vt
        let help :=
          match footer with
          | none => false
          | some row =>
            row ≥ 9 && rowText vt (row - 1) == "" && (rowText vt row).startsWith "  ↵ attach" &&
              has (rowText vt row) "↑↓ move" &&
              has (rowText vt row) "^L refresh" &&
              has (rowText vt row) "esc / ^C quit" &&
              (vt.getCell 2 row).pen.dim
        s.text "\x03"
        return layout && help && (← restored s 130)
  check e "create-frame"
      "picker query text stays undimmed and the explicit creation row changes Enter help" fun f =>
      withPrompt f.picker #[] fun s => do
        unless ← s.typeQuery "new-session" "new-session" do
          return false
        let vt ← s.capture "create-frame"
        let screen := String.fromUTF8! (ByteArray.mk (screenText vt).toArray)
        let shown :=
          rowText vt 2 == "  › new-session 0" && !(vt.getCell 4 2).pen.dim &&
            (vt.getCell 16 2).pen.dim &&
            rowText vt 4 == "  ▸ + Create new-session" &&
            (vt.getCell 4 4).pen.reverse &&
            has screen "  ↵ create" &&
            has screen "↑↓ move" &&
            has screen "esc / ^C quit" &&
            !has screen "↵ attach" &&
            !has screen "Find or create a session" &&
            (List.range vt.rowCount).all (fun row => (underlined vt row).isEmpty) &&
            lastColumnBlank vt
        return shown && (← acceptThenCancel s) && (← f.visits) == attachVisit ["new-session"]
  check e "hidden-groups"
      "picker sums up the rows its window leaves out by typeable groups whose counts add up"
      fun f => do
      let names := (List.range 4).map (s!"ag-build-{·}") ++ (List.range 6).map (s!"ag-test-{·}")
      f.listing (namesListing names)
      withPrompt f.picker #[] fun s => do
          let vt ← s.capture "hidden-groups"
          let header :=
            (rowText vt 0).trimAscii.toString ==
              String.intercalate " · "
                (Linger.Display.View.headerParts [] (names.map fun _ => default))
          let window :=
            rowText vt 4 == "  ▸   ? ag-build-0 (busy)" &&
              rowText vt 8 == "      ? ag-test-0  (busy)" &&
              rowText vt 9 == "    … 5 more: ag-test 5" &&
              (vt.getCell 4 9).pen.dim
          unless ← s.typeQuery "ag-test" "ag-test" do
            return false
          let narrowed ← s.capture "hidden-groups-typed"
          let typed := rowText narrowed 2 == "  › ag-test 6" && rowText narrowed 9 == "    … 1 more"
          s.text "\x03"
          return header && window && typed && (← restored s 130)
  check e "unchanged-keys"
      "picker clamped movement, empty editing and ignored controls cause no repaint" fun f =>
      withPrompt f.picker #[] fun s => do
        let start ← s.mark
        s.text "\x1b[A\x10\x1b[H\x7f\x08\x15\x00\x07"
        s.text "\x1b[B"
        let moved ← s.selected "Beta" start
        unless ← s.idle do
          return false
        let quiet ← s.paintedOnly start
        s.text "\x03"
        return moved && quiet && (← restored s 130)

private def Fixture.waitListing (f : Fixture) (serial : Nat) (completed : Bool := false) :
    IO Bool :=
  await s!"listing {serial} to {if completed then "complete" else "start"}"
    ((f.root / s!"list-{if completed then "completed" else "started"}-{serial}").pathExists)

private def Fixture.waitListings (f : Fixture) (first last : Nat) : IO Bool := do
  for serial in [first:last + 1] do
    unless ← f.waitListing serial true do
      return false
  return true

private def Session.waitListing (s : Session) (serial : Nat) (completed : Bool := false) :
    IO Bool :=
  s.await s!"listing {serial} to {if completed then "complete" else "start"}"
    ((s.fixture.root / s!"list-{if completed then "completed" else "started"}-{serial}").pathExists)

private def Session.waitListings (s : Session) (first last : Nat) : IO Bool := do
  for serial in [first:last + 1] do
    unless ← s.waitListing serial true do
      return false
  return true

private def Fixture.releaseListing (f : Fixture) (serial : Nat) : IO Unit :=
  IO.FS.writeFile (f.root / s!"release-listing-{serial}") ""

private def Fixture.listings (f : Fixture) : IO (List (Bool × Nat)) := do
  let kinds :=
    (lines (← f.calls)).filterMap fun record =>
      if record == (listed.dropEnd 1).toString then some true
      else if record == ((call ["ls", "--porcelain"]).dropEnd 1).toString then some false else none
  let starts :=
    (lines (← readText (f.root / "list-starts"))).filterMap fun line =>
      ((line.splitOn "\t")[2]?).bind String.toNat?
  return kinds.zip starts

private def Fixture.listingKind (f : Fixture) (serial : Nat) : IO (Option Bool) := do
  unless ← f.waitListing serial do
    return none
  return ((← f.listings)[serial - 1]?).map (·.1)

private def Fixture.completedAt (f : Fixture) (serial : Nat) : IO (Option Nat) := do
  return (← readText (f.root / s!"list-completed-{serial}")).trimAscii.toString.toNat?

private def refreshChecks (e : Env) : IO Unit := do
  check e "refresh-reordered"
      "automatic refresh retains query and exact highlighted target across changed ordering"
      fun f =>
      withPrompt f.picker #[] fun s => do
        unless ← s.typeQuery "a" "a" do
          return false
        let selection ← s.mark
        s.text "\x0e"
        unless ← s.selected "Beta" selection do
          return false
        let start ← s.mark
        f.listing (namesListing ["Gamma", "Delta", "Alpha", "Beta"])
        unless ← s.untilRow "Delta" start do
          return false
        unless ← s.selected "Beta" start do
          return false
        let vt ← s.capture "reordered-frame"
        let screen := String.fromUTF8! (ByteArray.mk (screenText vt).toArray)
        let retained := has screen "  › a" && has screen "  ▸   ? Beta  (busy)"
        return retained && (← acceptThenCancel s) && (← f.visits) == attachVisit ["Beta"]
  check e "refresh-activity"
      "automatic refresh keeps each running session's row where it was when it starts or stops saying it works"
      fun f => do
      f.listing
          (jsonListing
            [[("name", "alpha"), ("status", "working")], [("name", "beta"), ("status", "idle")]])
      withPrompt f.picker #[] fun s => do
          unless ← s.untilRow "⣷ alpha" do
            return false
          unless ← s.untilRow "⣀ beta" do
            return false
          let before ← s.capture "activity-before"
          let start ← s.mark
          f.listing
              (jsonListing
                [[("name", "alpha"), ("status", "idle")],
                  [("name", "beta"), ("status", "working")]])
          unless ← s.untilRow "⣀ alpha" start do
            return false
          unless ← s.untilRow "⣷ beta" start do
            return false
          let after ← s.capture "activity-after"
          let rowOf := fun (vt : Vt) (name : String) =>
            (List.range vt.rowCount).find? fun row => has (rowText vt row) name
          let kept :=
            match rowOf before "alpha", rowOf before "beta" with
            | some alpha, some beta =>
              alpha < beta && rowOf after "alpha" == some alpha && rowOf after "beta" == some beta
            | _, _ => false
          return kept && (← s.selected "alpha" start) && (← acceptThenCancel s) &&
              (← f.visits) == attachVisit ["alpha"]
  check e "refresh-unanswered"
      "automatic refresh keeps the mark and the state a row shows while its daemon answers no listing"
      fun f => do
      let row (name : String) (status : Linger.Display.Status.Status) :=
        [("name", name), ("state", "live")] ++ Linger.Display.Listing.statusFields status
      f.listing (jsonListing [row "alpha" ⟨.asked, .idle⟩, row "beta" ⟨.none, .idle⟩])
      withPrompt f.picker #[] fun s => do
          unless ← s.untilRow "⚑ ⣀ alpha" do
            return false
          let start ← s.mark
          f.listing (jsonListing [row "alpha" ⟨.none, .unknown⟩, row "beta" ⟨.none, .working⟩])
          unless ← s.untilRow "⣷ beta" start do
            return false
          let after ← s.capture "unanswered-after"
          let kept := (List.range after.rowCount).any fun k => has (rowText after k) "⚑ ⣀ alpha"
          s.text "\x03"
          return kept && (← restored s 130) && (← f.visits) == listed
  check e "refresh-keeps-order"
      "automatic refresh keeps the rows a visit shows where they are, a vanished row closing up and a new one last, until Ctrl-L sorts them again"
      fun f => do
      f.listing
          (jsonListing
            [[("name", "alpha"), ("status", "idle")], [("name", "beta"), ("status", "idle")],
              [("name", "gamma"), ("status", "idle")]])
      withPrompt f.picker #[] fun s => do
          unless ← s.untilRow "⣀ gamma" do
            return false
          let rowOf := fun (vt : Vt) (name : String) =>
            (List.range vt.rowCount).find? fun row => has (rowText vt row) name
          let start ← s.mark
          f.listing
              (jsonListing
                [[("name", "alpha"), ("status", "idle")],
                  [("name", "gamma"), ("status", "idle"), ("attention", "asked")],
                  [("name", "delta"), ("status", "idle"), ("attention", "asked")]])
          unless ← s.untilRow "⚑ ⣀ delta" start do
            return false
          let kept ← s.capture "kept-order"
          let pressed ← s.mark
          s.text "\x0c"
          let _ ←
            s.untilScreen
                (fun vt =>
                  rowOf vt "gamma" == some 4 && rowOf vt "delta" == some 5 &&
                    rowOf vt "alpha" == some 6)
                pressed "the rows gamma, delta and alpha in the order Ctrl-L sorts"
          let sorted ← s.capture "sorted-order"
          IO.FS.writeFile (f.root / "order-observation")
              s!"kept={[rowOf kept "alpha", rowOf kept "beta", rowOf kept "gamma", rowOf kept "delta"]}\nsorted={[rowOf sorted "alpha", rowOf sorted "gamma", rowOf sorted "delta"]}\n"
          let keptOrder :=
            rowOf kept "alpha" == some 4 && rowOf kept "gamma" == some 5 &&
              rowOf kept "delta" == some 6 &&
              rowOf kept "beta" == none
          let sortedOrder :=
            rowOf sorted "gamma" == some 4 && rowOf sorted "delta" == some 5 &&
              rowOf sorted "alpha" == some 6
          let highlight ← s.selected "alpha" pressed
          s.text "\x03"
          return keptOrder && sortedOrder && highlight && (← restored s 130) &&
              (← f.visits) == listed
  check e "refresh-columns"
      "automatic refresh keeps each column's width, cutting a longer value, until Ctrl-L lays the rows out again"
      fun f => do
      f.listing
          (jsonListing
            [[("name", "alpha"), ("pid", "1"), ("cmd", "sh"), ("description", "ab")],
              [("name", "beta"), ("pid", "1"), ("cmd", "sh"), ("description", "cd")]])
      withPrompt f.picker #[] fun s => do
          unless ← s.untilRow "? alpha ab" do
            return false
          let start ← s.mark
          f.listing
              (jsonListing
                [[("name", "alpha"), ("pid", "1"), ("cmd", "sh"), ("description", "abcdefgh")],
                  [("name", "beta"), ("pid", "1"), ("cmd", "sh"), ("description", "cd")]])
          let kept ← s.untilRow "? alpha a…" start
          let pressed ← s.mark
          s.text "\x0c"
          let laidOut ← s.untilRow "? alpha abcdefgh" pressed
          let beta ← s.untilRow "? beta  cd" pressed
          s.text "\x03"
          return kept && laidOut && beta && (← restored s 130) && (← f.visits) == listed
  check e "refresh-removed"
      "automatic refresh clamps a removed selection while preserving an invalid creation query"
      fun f => do
      f.listing (namesListing ["one -. x", "two -. x", "three -. x"])
      withPrompt f.picker #[] fun s => do
          unless ← s.typeQuery "-. " "-. " do
            return false
          let selection ← s.mark
          s.text "\x1b[F"
          unless ← s.selected "three -. x" selection do
            return false
          let start ← s.mark
          f.listing (namesListing ["first -. x", "last -. x"])
          unless ← s.selected "last -. x" start do
            return false
          let vt ← s.capture "removed-frame"
          let screen := String.fromUTF8! (ByteArray.mk (screenText vt).toArray)
          return has screen "  › -." && !has screen "Create " && (← acceptThenCancel s) &&
              (← f.visits) == attachVisit ["last -. x"]
  check e "refresh-created"
      "automatic refresh turns a highlighted creation into the same existing target and attach help"
      fun f => do
      f.listing (namesListing ["workshop", "workbench"])
      withPrompt f.picker #[] fun s => do
          unless ← s.typeQuery "work" "work" do
            return false
          let selection ← s.mark
          s.text "\x1b[F"
          unless ← s.selected "+ Create work" selection do
            return false
          let start ← s.mark
          f.listing (namesListing ["work", "workshop", "workbench"])
          unless ← s.selected "work" start do
            return false
          let vt ← s.capture "created-frame"
          let screen := String.fromUTF8! (ByteArray.mk (screenText vt).toArray)
          return has screen "  › work" && has screen "  ▸   ? work      (busy)\n" &&
              !has screen "Create work" &&
              has screen "↵ attach" &&
              (← acceptThenCancel s) &&
              (← f.visits) == attachVisit ["work"]

private def refreshKeyChecks (e : Env) : IO Unit := do
  check e "ctrl-l-refresh"
      "picker Ctrl-L clears and redraws the whole screen, keeps query and highlight and lists remote hosts again at once"
      fun f => do
      f.listing (namesListing ["Beta", "Bravo"])
      IO.FS.writeFile (f.root / "hold-listing-from") "3"
      withPrompt f.picker #[] fun s => do
          unless ← s.typeQuery "B" "B" do
            return false
          let selection ← s.mark
          s.text "\x1b[F"
          unless ← s.selected "+ Create B" selection do
            return false
          unless ← s.waitListing 3 do
            return false
          let start ← s.mark
          s.text "\x0c"
          let cleared ← s.untilOutput (hasBytes · fullFrame) start "the frame Ctrl-L paints"
          f.releaseListing 3
          let fetched ← f.listingKind 4
          f.releaseListing 4
          let relisted ← f.waitListing 4 true
          let settled ← s.waitListing 5
          let vt ← s.capture "ctrl-l-frame"
          let output ← s.output.get
          let covered :=
            (Vt.init 80 12).feedBytes (ByteArray.mk (List.replicate (80 * 12) 0x58).toArray)
          let redrawn :=
            screenText (covered.feedBytes (output.extract start output.size)) == screenText vt
          let screen := String.fromUTF8! (ByteArray.mk (screenText vt).toArray)
          IO.FS.writeFile (f.root / "ctrl-l-observation")
              s!"listings={← f.listings}\ncleared={cleared}\nfetched={fetched}\n\
                redrawn={redrawn}\nsettled={settled}\n"
          s.text "\x03"
          return cleared && fetched == some true && relisted && settled && redrawn &&
              has screen "  › B" &&
              has screen "  ▸ + Create B" &&
              (← restored s 130) &&
              (← f.visits) == listed
  check e "frames-keep-rest"
      "picker frames and updates reach a client as written, ask nothing and leave the modes, cursor shape and title of the terminal it takes"
      fun f => do
      f.listing (namesListing ["Beta", "Bravo"])
      withPrompt f.picker #[] fun s => do
          unless ← s.typeQuery "B" "B" do
            return false
          let selection ← s.mark
          s.text "\x1b[B"
          unless ← s.selected "Bravo" selection do
            return false
          let start ← s.mark
          s.text "\x0c"
          let cleared ← s.untilOutput (hasBytes · fullFrame) start "the frame Ctrl-L paints"
          s.text "\x03"
          let clean ← restored s 130
          let output ← s.output.get
          let some stop := findText output "MANAGER-EXIT:" | return false
          let before :=
            (Vt.init 80 12).feedBytes (ByteArray.mk (Terminal.Render.shapeAnsi 6).toArray)
          let after := before.feedBytes (output.extract 0 stop)
          let some entered := findBytes output Linger.Selector.Picker.enterAnsi | return false
          let some left := findBytes output Linger.Selector.Picker.exitAnsi | return false
          let taken := entered + Linger.Selector.Picker.enterAnsi.length
          let frames := (output.extract taken left).toList
          let fed :=
            Terminal.Mediation.feed (before.feedBytes (output.extract 0 taken)) .ground frames
          IO.FS.writeFile (f.root / "rest-observation")
              s!"cleared={cleared}\nclean={clean}\nshape={after.getModes.cursorShape}\n\
                title={after.windowTitle}\nalt={(Terminal.Vt.stick after).alt}\n\
                frames={frames.length}\nvisible={fed.visible == frames}\n\
                replies={fed.replies.length}\nasks={fed.asks}\nnotice={fed.notice.isSome}\n\
                marks={fed.marks.length}\nprogress={fed.progress.isSome}\n"
          return cleared && clean && after.getModes == before.getModes &&
              after.getModes.cursorShape == 6 &&
              after.windowTitle == "" &&
              !(Terminal.Vt.stick after).alt &&
              !frames.isEmpty &&
              fed.visible == frames &&
              fed.replies.isEmpty &&
              !fed.asks &&
              fed.notice.isNone &&
              fed.marks.isEmpty &&
              fed.progress.isNone
  check e "frames-ascii"
      "picker rows read as ASCII on a terminal a program left in DEC Special Graphics, and the terminal has its character sets back once the picker gives it back"
      fun f => do
      f.listing (namesListing ["Beta", "Bravo"])
      withPrompt f.picker #[] fun s => do
          unless ← s.typeQuery "B" "B" do
            return false
          s.text "\x03"
          let clean ← restored s 130
          let output ← s.output.get
          let some entered := findBytes output Linger.Selector.Picker.enterAnsi | return false
          let some left := findBytes output Linger.Selector.Picker.exitAnsi | return false
          let some stop := findText output "MANAGER-EXIT:" | return false
          let graphics :=
            Terminal.Render.escCharset 0x28 0x30 ++ Terminal.Render.escCharset 0x29 0x30 ++ [0x0E]
          let before :=
            ((Vt.init 80 12).feedBytes (output.extract 0 entered)).feedBytes
              (ByteArray.mk graphics.toArray)
          let shown := before.feedBytes (output.extract entered left)
          let after := shown.feedBytes (output.extract left stop)
          let rows := (List.range shown.rowCount).map (rowText shown)
          let sets := Terminal.Vt.stick after
          IO.FS.writeFile (f.root / "charset-observation")
              s!"clean={clean}\nrows={rows}\ng0={sets.g0}\ng1={sets.g1}\nso={sets.so}\n"
          return clean && rows.any (has · "Beta") && rows.any (has · "Bravo") && sets.g0 &&
              sets.g1 &&
              sets.so
  check e "frames-region"
      "picker frames show every row as they are written on a terminal a program left on the alternate screen with a scroll region, and the scroll region is the whole screen once the picker gives the terminal back"
      fun f => do
      f.listing (namesListing ["Beta", "Bravo"])
      withPrompt f.picker #[] fun s => do
          unless ← s.typeQuery "B" "B" do
            return false
          s.text "\x03"
          let clean ← restored s 130
          let output ← s.output.get
          let some entered := findBytes output Linger.Selector.Picker.enterAnsi | return false
          let some left := findBytes output Linger.Selector.Picker.exitAnsi | return false
          let some stop := findText output "MANAGER-EXIT:" | return false
          let region := modeSet 1049 true ++ Terminal.Render.csiNum2 1 6 0x72
          let taken := entered + Linger.Selector.Picker.enterAnsi.length
          let fresh := (Vt.init 80 12).feedBytes (output.extract 0 entered)
          let before := fresh.feedBytes (ByteArray.mk region.toArray)
          let same :=
            lockstep (before.feedBytes (output.extract entered taken))
              (fresh.feedBytes (output.extract entered taken)) (output.extract taken left)
          let after := before.feedBytes (output.extract entered stop)
          let sets := Terminal.Vt.stick after
          IO.FS.writeFile (f.root / "region-observation")
              s!"clean={clean}\nsame={same}\ntop={sets.top}\nbot={sets.bot}\n\
                rows={after.rowCount}\n"
          return clean && same && sets.top == 0 && sets.bot + 1 == after.rowCount
  check e "frames-osc"
      "picker frames leave the rows and the title of a terminal a program left inside a window title it never ended as they leave those of one without it"
      fun f => do
      f.listing (namesListing ["Beta", "Bravo"])
      withPrompt f.picker #[] fun s => do
          unless ← s.typeQuery "B" "B" do
            return false
          s.text "\x03"
          let clean ← restored s 130
          let output ← s.output.get
          let some entered := findBytes output Linger.Selector.Picker.enterAnsi | return false
          let some left := findBytes output Linger.Selector.Picker.exitAnsi | return false
          let unended := [0x1B, 0x5D, 0x32, 0x3B, 0x61, 0x62, 0x63]
          let taken := entered + Linger.Selector.Picker.enterAnsi.length
          let fresh := (Vt.init 80 12).feedBytes (output.extract 0 entered)
          let before := fresh.feedBytes (ByteArray.mk unended.toArray)
          let same := lockstep before fresh (output.extract entered left)
          let titled := (before.feedBytes (output.extract entered taken)).windowTitle
          IO.FS.writeFile (f.root / "osc-observation")
              s!"clean={clean}\nsame={same}\ntaken={titled}\nwas={before.windowTitle}\n"
          return clean && same
  check e "ctrl-r-ignored"
      "picker Ctrl-R preserves query and highlight without repaint or a listing of its own" fun f =>
      do
      f.listing (namesListing ["Beta", "Bravo"])
      IO.FS.writeFile (f.root / "hold-listing-from") "3"
      withPrompt f.picker #[] fun s => do
          unless ← s.typeQuery "B" "B" do
            return false
          let selection ← s.mark
          s.text "\x1b[F"
          unless ← s.selected "+ Create B" selection do
            return false
          unless ← s.waitListing 3 do
            return false
          let start ← s.mark
          s.text "\x12"
          s.text "\x1b[A"
          let moved ← s.selected "Bravo" start
          let quiet ← s.paintedOnly start
          let down ← s.mark
          s.text "\x1b[B"
          let back ← s.selected "+ Create B" down
          f.releaseListing 3
          let fetched ← f.listingKind 4
          f.releaseListing 4
          let relisted ← f.waitListing 4 true
          let ended ← f.completedAt 3
          let listings ← f.listings
          let paused :=
            match ended, listings[3]? with
            | some ended, some (_, began) => began ≥ ended + 1000
            | _, _ => false
          let gaps := (listings.zip listings.tail).map fun ((_, a), (_, b)) => b - a
          let settled ← s.waitListing 5
          let vt ← s.capture "ctrl-r-frame"
          let screen := String.fromUTF8! (ByteArray.mk (screenText vt).toArray)
          IO.FS.writeFile (f.root / "ctrl-r-observation")
              s!"listings={listings}\nthird-ended={ended}\nfetched={fetched}\ngaps={gaps}\n\
                quiet={quiet}\nmoved={moved}\nback={back}\nsettled={settled}\n"
          s.text "\x03"
          return fetched == some false && relisted && paused && quiet && moved && back && settled &&
              gaps.all (· ≥ 850) &&
              has screen "  › B" &&
              has screen "  ▸ + Create B" &&
              (← restored s 130) &&
              (← f.visits) == listed
  check e "idle-refresh"
      "picker repeats complete listings about one second apart without repainting unchanged snapshots"
      fun f =>
      withPrompt f.picker #[] fun s => do
        let start ← s.mark
        let repeated ← s.waitListings 1 3
        let quiet := (← s.mark) == start
        let starts :=
          (lines (← readText (f.root / "list-starts"))).filterMap fun line =>
            ((line.splitOn "\t")[2]?).bind String.toNat?
        let gaps := (starts.zip starts.tail).map fun (a, b) => b - a
        IO.FS.writeFile (f.root / "attempt-gaps-ms") (reprStr gaps)
        let spaced := starts.length ≥ 3 && gaps.all (· ≥ 850)
        s.text "\x03"
        return repeated && quiet && spaced && (← restored s 130) && (← f.visits) == listed &&
            !(← (f.root / "listing-overlap").pathExists)

private def refreshRemoteChecks (e : Env) : IO Unit := do
  check e "remote-on-events"
      "picker lists local rows every second and queries remote hosts only when it opens and on Ctrl-L"
      fun f => do
      f.listing
          (jsonListing
            [[("name", "Alpha"), ("status", "idle")], [("name", "work@host"), ("status", "idle")]])
      IO.FS.writeFile (f.root / "hold-listing-from") "8"
      withPrompt f.picker #[] fun s => do
          unless ← f.waitListing 1 true do
            return false
          let start ← s.mark
          f.listing
              (jsonListing
                [[("name", "Beta"), ("status", "idle")],
                  [("name", "next@host"), ("status", "idle")]])
          unless ← s.untilRow "Beta" start do
            return false
          unless ← f.waitListings 2 7 do
            return false
          unless ← s.waitListing 8 do
            return false
          let localFrame ← s.capture "local-refresh-frame"
          let localScreen := String.fromUTF8! (ByteArray.mk (screenText localFrame).toArray)
          let held := has localScreen "work@host" && !has localScreen "next@host"
          let before ← f.listings
          let start ← s.mark
          s.text "\x0c"
          let cleared ← s.untilOutput (hasBytes · fullFrame) start "the frame Ctrl-L paints"
          f.releaseListing 8
          let fetched ← f.listingKind 9
          f.releaseListing 9
          let shown ←
            if fetched != some true then
              pure false
            else
              s.untilScreen
                  (fun vt =>
                    (List.range vt.rowCount).any fun row => has (rowText vt row) "next@host")
                  start "the remote row next@host"
          let remoteFrame ← s.capture "remote-refresh-frame"
          let remoteScreen := String.fromUTF8! (ByteArray.mk (screenText remoteFrame).toArray)
          s.text "\x03"
          let clean ← restored s 130
          let gaps := (before.zip before.tail).map fun ((_, a), (_, b)) => b - a
          IO.FS.writeFile (f.root / "cadence-observation")
              s!"before={before}\ncleared={cleared}\nfetched={fetched}\ngaps={gaps}\n"
          let opened := before.map (·.1) == true :: List.replicate (before.length - 1) false
          return held && before.length == 8 && opened && gaps.all (· ≥ 850) && cleared && shown &&
              has remoteScreen "Beta" &&
              !has remoteScreen "work@host" &&
              fetched == some true &&
              clean &&
              (← f.visits) == listed &&
              !(← (f.root / "listing-overlap").pathExists)
  check e "remote-age"
      "picker header says how long ago it listed the remote rows, as a row says its last output's age, updates it with each listing by repainting that row alone, and gives no age once no remote row is left"
      fun f => do
      f.listing
          (jsonListing
            [[("name", "Alpha"), ("status", "idle")],
              [("name", "work@host"), ("status", "working")]])
      withPrompt f.picker #[] fun s => do
          let parts := Linger.Display.View.headerParts [] [⟨.none, .idle⟩, ⟨.none, .working⟩]
          let ageOf := fun (vt : Vt) =>
            (List.range 3600).find? fun n =>
              (rowText vt 0).trimAscii.toString ==
                String.intercalate " · " (parts ++ [s!"remote {Linger.Display.Listing.ago n}"])
          unless ← s.untilScreen (fun vt => (ageOf vt).any (· ≥ 1)) 0 "the header to give an age" do
            return false
          let older ← s.capture "remote-age-first"
          let start ← s.mark
          let later := fun (vt : Vt) => (ageOf vt).any fun n => (ageOf older).any (· < n)
          unless ← s.untilScreen later start "the header to give a later age" do
            return false
          let newer ← s.capture "remote-age-next"
          let output ← s.output.get
          let written := output.extract start output.size
          let headerOnly :=
            hasText written "\x1b[1;1H" && !hasText written "\x1b[H" &&
              (List.range (newer.rowCount - 1)).all fun k => !hasText written s!"\x1b[{k + 2};1H"
          f.listing (jsonListing [[("name", "Alpha"), ("status", "idle")]])
          let cleared ← s.mark
          s.text "\x0c"
          let plain :=
            String.intercalate " · " (Linger.Display.View.headerParts [] [⟨.none, .idle⟩])
          let gone ←
            s.untilScreen (fun vt => (rowText vt 0).trimAscii.toString == plain) cleared
                "the header to give no age"
          let asked := ((← f.listings).zipIdx.filter (·.1.1)).getLast?.map (·.2 + 1)
          let settled ← s.waitListing (asked.getD 0 + 2)
          let after ← s.capture "remote-age-gone"
          let screen := String.fromUTF8! (ByteArray.mk (screenText after).toArray)
          IO.FS.writeFile (f.root / "age-observation")
              s!"first={ageOf older}\nnext={ageOf newer}\nheader-only={headerOnly}\n\
                gone={gone}\nasked={asked}\nsettled={settled}\n\
                header-after={rowText after 0}\nlistings={← f.listings}\n"
          s.text "\x03"
          return headerOnly && gone && settled && (rowText after 0).trimAscii.toString == plain &&
              !has screen "work@host" &&
              (← restored s 130) &&
              (← f.visits) == listed

private def refreshFailureChecks (e : Env) : IO Unit := do
  for (slug, text, rc, error) in
    [("failure", (namesListing ["Partial"]), 9, "could not list sessions (exit 9)"),
      ("duplicate", (namesListing ["Fresh", "Fresh"]), 1, "duplicate session target"),
      ("malformed", namesListing ["Fresh"] ++ "{\"extra\":[],\"name\":\"bad\"}\n", 1,
        "a listing that is not the JSON Lines of session records")] do
    check e s!"refresh-{slug}"
        s!"automatic refresh rejects the entire bad snapshot and prints an error after restoration ({slug})"
        fun f =>
        withPrompt f.picker #[] fun s => do
          f.listing text (if slug == "failure" then rc else 0)
          let visible ← s.until error
          let clean ← restored s rc
          let out ← s.output.get
          return visible && clean && !hasText out "Partial" && !hasText out "Fresh" &&
              ordered out (modeSet 1049 false) error.toUTF8.toList &&
              (← numberFile (f.root / "list-count")) ≥ 2 &&
              (← f.visits) == listed
  check e "refresh-partial"
      "incomplete listing output cannot replace displayed rows and keyboard editing stays responsive"
      fun f => do
      f.listing (namesListing ["alpha.x", "beta.x", "gamma.x"])
      f.listingFor 2 (namesListing ["beta.x", "new.x"])
      IO.FS.writeFile (f.root / "listing-prefix") (namesListing ["ready.x"])
      IO.FS.writeFile (f.root / "hold-listing-from") "2"
      withPrompt f.picker #[] fun s => do
          unless ← f.waitListing 2 do
            return false
          unless ← s.typeQuery "." "." do
            return false
          let selection ← s.mark
          s.text "\x0e"
          unless ← s.selected "beta.x" selection do
            return false
          let before ← s.capture "partial-frame"
          let beforeText := String.fromUTF8! (ByteArray.mk (screenText before).toArray)
          let incomplete :=
            has beforeText "beta.x" && !has beforeText "ready.x" && !has beforeText "new.x"
          let start ← s.mark
          f.releaseListing 2
          unless ← s.untilRow "new.x" start do
            return false
          unless ← s.selected "beta.x" start do
            return false
          let vt ← s.capture "complete-frame"
          let screen := String.fromUTF8! (ByteArray.mk (screenText vt).toArray)
          s.text "\x03"
          return incomplete && has screen "ready.x" && has screen "new.x" && has screen "  › ." &&
              !has screen "alpha.x" &&
              (← restored s 130)
  check e "refresh-input-order"
      "completed refresh follows displayed navigation and paints before the next accepted key"
      fun f => do
      f.listing (namesListing ["alpha.x", "beta.x", "gamma.x"])
      f.listingFor 2 (namesListing ["beta.x", "delta.x", "gamma.x", "alpha.x"])
      IO.FS.writeFile (f.root / "hold-listing-from") "2"
      withPrompt f.picker #[] fun s => do
          unless ← s.typeQuery "." "." do
            return false
          f.listing (namesListing ["beta.x", "delta.x", "gamma.x", "alpha.x"])
          unless ← f.waitListing 2 do
            return false
          let start ← s.mark
          s.text "\x0e"
          f.releaseListing 2
          unless ← s.untilRow "delta.x" start do
            return false
          let vt ← s.capture "ready-frame"
          let displayed := rowText vt 5 == "  ▸   ? beta.x  (busy)" && has (rowText vt 7) "delta.x"
          IO.FS.removeFile (f.root / "hold-listing-from")
          let start ← s.mark
          s.text "\x0e"
          unless ← s.selected "gamma.x" start do
            return false
          return displayed && (← acceptThenCancel s) && (← f.visits) == attachVisit ["gamma.x"]

private def refreshSlowChecks (e : Env) : IO Unit := do
  for (phase, serial) in [("initial", 1), ("refresh", 2)] do
    for (slug, key) in [("ctrl-c", "\x03"), ("escape", "\x1b")] do
      let caseName := if serial == 1 then s!"initial-cancel-{slug}" else s!"slow-cancel-{slug}"
      check e caseName
          s!"slow {phase} listing owns one child, accepts keyboard input, cancels promptly and reaps that child ({slug})"
          fun f => do
          IO.FS.writeFile (f.root / "hold-listing-from") (toString serial)
          withSession f.picker #[] fun s => do
              if serial == 2 then
                unless ← s.prompt do
                  return false
              unless ← f.waitListing serial do
                return false
              let pid ← numberFile (f.root / s!"list-started-{serial}")
              let live := pid > 0 && (← alive (UInt32.ofNat pid))
              let start ← s.mark
              s.text (if serial == 1 then "\rB" else "B")
              let responsive ← s.untilAny ["  › B", "linger> B"] start
              s.observe 1200
              let one :=
                (← numberFile (f.root / "list-count")) == serial &&
                  !(← (f.root / "listing-overlap").pathExists)
              let start ← s.mark
              let began ← monotonicMs
              s.text key
              let promptExit ← s.until "MANAGER-EXIT:130" start
              let elapsed := (← monotonicMs) - began
              let reaped ←
                await s!"the held listing's child {pid} to be gone" do
                    return pid > 0 && !(← alive (UInt32.ofNat pid))
              IO.FS.writeFile (f.root / "cancel-observation")
                  s!"pid={pid}\nalive-before={live}\nkeyboard-responsive={responsive}\none-in-flight={one}\nexit-within-deadline={promptExit}\nelapsed-ms={elapsed}\nchild-gone={reaped}\n"
              return live && responsive && one && promptExit && reaped && (← restored s 130) &&
                  (← f.visits) == listed
  check e "resize"
      "picker probe redraw fits a resized terminal and clips wide text without changing its target"
      fun f => do
      let target := "wide@界界界界Z"
      f.listing (namesListing [target, "second", "third", "fourth"])
      withPrompt f.picker #[]
          (fun s => do
            unless ← s.until target do
              return false
            let start ← s.mark
            s.client.resize 16 4
            unless ← s.until "wide@" start do
              return false
            let out ← s.output.get
            let frame := out.extract start out.size
            let vt := (Vt.init 16 4).feedBytes frame
            let screen := ByteArray.mk (screenText vt).toArray
            IO.FS.writeBinFile (f.root / "resized-frame.bin") frame
            IO.FS.writeBinFile (f.root / "screen.txt") screen
            let fits := hasText screen "  ▸   ? wide@界" && !hasText screen "Z" && lastColumnBlank vt
            s.client.resize 80 12
            unless ← s.prompt "" (← s.mark) do
              return false
            return fits && (← acceptThenCancel s) && (← f.visits) == attachVisit [target])
          "both" 80 12
  check e "sigwinch"
      "picker paints every row again for a resize SIGWINCH tells, one that ends at the size it began at too, and none for a stop and a continue alone"
      fun f =>
      withPrompt f.picker #[] fun s => do
        let pid ← numberFile (f.root / "manager-pid")
        let paused (between : IO Unit) : IO Bool := do
          unless ← f.signal pid sigstop do
            return false
          unless ← await s!"the picker {pid} to stop" (stopped (UInt32.ofNat pid)) do
            return false
          between
          unless ← f.signal pid sigcont do
            return false
          await s!"the picker {pid} to run again" (return !(← stopped (UInt32.ofNat pid)))
        let start ← s.mark
        unless ← paused (pure ()) do
          return false
        s.observe 1000
        let output ← s.output.get
        let alone := !hasBytes (output.extract start output.size) fullFrame
        let start ← s.mark
        let resize : IO Unit := do
          s.client.resize 40 6
          s.client.resize 80 12
        unless ← paused resize do
          return false
        let told ← s.untilOutput (hasBytes · fullFrame) start "the frame a resize paints"
        let vt ← s.capture "sigwinch-frame"
        let output ← s.output.get
        let covered :=
          (Vt.init 80 12).feedBytes (ByteArray.mk (List.replicate (80 * 12) 0x58).toArray)
        let redrawn :=
          screenText (covered.feedBytes (output.extract start output.size)) == screenText vt
        IO.FS.writeFile (f.root / "sigwinch-observation")
            s!"alone={alone}\ntold={told}\nredrawn={redrawn}\n"
        s.text "\x03"
        return alone && told && redrawn && (← restored s 130) && (← f.visits) == listed
  for (slug, description, rows) in [("one-row", "one-row", 1), ("two-rows", "two-row", 2)] do
    check e slug s!"picker probe keeps its current candidate visible in a {description} terminal"
        fun f =>
        withSession f.picker #[]
          (fun s => do
            let shown ← s.until "Alpha"
            let vt := (Vt.init 40 rows).feedBytes (← s.output.get)
            let screen := ByteArray.mk (screenText vt).toArray
            IO.FS.writeBinFile (f.root / "screen.txt") screen
            let visible :=
              shown && rowText vt (rows - 1) == "  ▸   ? Alpha (busy)" &&
                !hasText screen "linger" &&
                !hasText screen "↵" &&
                lastColumnBlank vt
            s.text "\x03"
            return visible && (← restored s 130) && (← f.visits) == listed)
          "both" 40 (UInt32.ofNat rows)

private def defaultChecks (e : Env) : IO Unit := do
  for empty in [true, false] do
    let slug := if empty then "empty-path" else "impostor-path"
    check e slug s!"picker probe uses its absolute executable for ls and attach ({slug})" fun f =>
        do
        let impostor := f.root / "bin" / "linger"
        writeProgram impostor
            s!"#!/bin/sh\nprintf hit >{quote (f.root / "impostor-hit").toString}\nexit 97\n"
        let path := if empty then "" else (f.root / "bin").toString
        let f := { f with env := f.env.push ("PATH", some path) }
        withPrompt f.picker #[] fun s => do
            return (← acceptThenCancel s) && !(← (f.root / "impostor-hit").pathExists) &&
                (← f.visits) == attachVisit ["Alpha"]
  for rc in [0, 7, 255] do
    check e s!"default-{rc}" s!"picker probe returns to a fresh picker after attach status {rc}"
        fun f => do
        IO.FS.writeFile (f.root / "attach-rc") (toString rc)
        withPrompt f.picker #[] fun s => do
            return (← acceptThenCancel s) && (← f.visits) == attachVisit ["Alpha"]
  check e "successive"
      "picker probe repeatedly attaches from fresh snapshots after statuses 0, 7 and 255" fun f =>
      withPrompt f.picker #[] fun s => do
        let remote := "-work@me@dev-a"
        let shellText := "work@host with 'spaces' $TERM"
        let mut expected := listed
        let mut count := 0
        let mut normal := true
        for (target, query, rc, next) in
          [("Beta", "B", 0, remote), (remote, "work", 7, shellText),
            (shellText, "host", 255, "Fresh")] do
          unless ← s.typeQuery query query do
            return false
          f.afterAttach (namesListing [next, s!"Other{count}"])
          IO.FS.writeFile (f.root / "attach-rc") (toString rc)
          s.text "\r"
          count := count + 1
          unless ← returned s next count do
            return false
          expected := expected ++ call ["attach", "--", target] ++ listed
          normal :=
            normal && (← beforeAttach s count count) && (← attachNormal f count) &&
              (← f.visits) == expected
        s.text "\x03"
        return normal && (← restored s 130 4) && (← f.visits) == expected
  check e "return-selects"
      "picker returns from an attach to the view it left, the attached row highlighted" fun f =>
      withPrompt f.picker #[] fun s => do
        let selection ← s.mark
        s.text "\x1b[B"
        unless ← s.selected "Beta" selection do
          return false
        f.afterAttach (namesListing ["Gamma", "Beta", "Alpha", "Delta"])
        s.text "\r"
        unless ← returned s "Beta" do
          return false
        let vt ← s.capture "return-frame"
        let rows :=
          ["Alpha", "Beta", "Gamma", "Delta"].zipIdx.all fun (name, index) =>
            has (rowText vt (4 + index)) name
        s.text "\x03"
        return rows && (← restored s 130 2) && (← beforeAttach s) && (← attachNormal f) &&
            (← f.visits) == attachVisit ["Beta"]
  for (slug, session, chosen) in
    [("inside-session", "Gamma", "Gamma"), ("inside-session-empty", "", "Alpha"),
      ("inside-session-gone", "Gone", "Alpha"), ("inside-session-renamed", "Delta", "Gamma")] do
    check e slug
        s!"picker opened inside a session starts on that session, or the top row without one ({slug})"
        fun f => do
        IO.FS.writeFile (f.root / "linger-session") session
        if slug == "inside-session-renamed" then
          makeClosed (f.root / "state").toString
          IO.FS.createDirAll (f.root / "state" / "names")
          IO.FS.writeFile (f.root / "state" / "names" / "Gamma") "Delta"
        let f := { f with env := f.env.push ("LINGER_DIR", some (f.root / "state").toString) }
        withPrompt f.picker #[] fun s => do
            let highlight ← s.selected chosen
            s.text "\x03"
            return highlight && (← restored s 130) && (← f.visits) == listed
  check e "return-listing-failure"
      "picker probe preserves a failed listing status after attach and restores the terminal"
      fun f =>
      withPrompt f.picker #[] fun s => do
        f.afterAttach (namesListing ["Partial"]) 9
        s.text "\r"
        let clean ← failureRestored s 9 "linger: could not list sessions (exit 9)" 1
        return clean && (← beforeAttach s) && (← attachNormal f) &&
            (← f.visits) == attachVisit ["Alpha"]
  check e "return-malformed"
      "picker probe rejects a malformed listing after attach before another picker visit" fun f =>
      withPrompt f.picker #[] fun s => do
        f.afterAttach (namesListing ["Next", "Next"])
        s.text "\r"
        let clean ← failureRestored s 1 "picker probe:" 1
        return clean && (← beforeAttach s) && (← attachNormal f) &&
            (← f.visits) == attachVisit ["Alpha"]

private def realCheck (e : Env) : IO Unit := do
  for (slug, query, name, existing) in
    [("real", "", "manager-live", true), ("real-create", "new-session", "new-session", false),
      ("real-default", "", "main", false)] do
    check e slug
        s!"linger attach {if existing then "attaches" else "creates"}, detaches and returns to selection with no linger on PATH ({slug})"
        fun f => do
        let owned : Env := { e with dir := (f.root / "state").toString }
        let state := System.FilePath.mk owned.dir
        let f :=
          { f with env := f.env ++ #[("LINGER_DIR", some owned.dir), ("SHELL", some "/bin/sh")] }
        if existing then
          let create ←
            withLaunchLock <|
                spawnGuarded
                  { cmd := e.bin, args := #["start", name, "/bin/sh"], env := f.env, stdin := .null,
                    stdout := .piped, stderr := .piped }
          let rc ← awaitChild create s!"linger start {name} to end"
          if rc != 0 then
            throw (IO.userError s!"manager live fixture failed: {← create.stderr.readToEnd}")
        try
          withPrompt f #["attach"] fun s => do
              let start ← s.mark
              if !query.isEmpty then
                unless ← s.typeQuery query query do
                  return false
              let row := if existing then name else s!"+ Create {name}"
              let shown ← s.selected row (if query.isEmpty then 0 else start)
              unless ← s.typeQuery "x" (query ++ "x") do
                return false
              let back ← s.mark
              unless ← s.typeQuery "\x7f" query do
                return false
              let shown := shown && (← s.selected row back)
              let untouched := existing || (← state.readDir).isEmpty
              IO.FS.writeFile (f.root / "before-accept")
                  s!"row-visible={shown}\nno-early-creation={untouched}\n"
              s.text "\r"
              let attached ← clientsReach owned name "1"
              let listing ← withLaunchLock (owned.out #["ls", "--porcelain"])
              IO.FS.writeFile (f.root / "after-accept") listing
              let names :=
                (records listing).filterMap fun (k, v) => if k == "name" then some v else none
              if !attached then
                return false
              let shellStart ← s.mark
              s.text "printf 'manager-live-%s\\n' \"$((20+22))\"\r"
              unless ← s.until "manager-live-42" shellStart do
                return false
              let saved ←
                if existing then
                  pure true
                else
                  await s!"the first save of {name} to land" (state / s!"{name}.ckpt").pathExists
              let beforeDetach ← s.mark
              s.client.detach
              unless ← s.prompt "" beforeDetach do
                return false
              unless ← s.selected name beforeDetach do
                return false
              let detached ← clientsReach owned name "0"
              IO.FS.writeFile (f.root / "after-detach")
                  (← withLaunchLock (owned.out #["ls", "--porcelain", "--", name]))
              s.text "\x03"
              return shown && untouched && saved && names == [name] && detached &&
                  (← termiosRestored s 130) &&
                  sequenceCount (← s.output.get) (modeSet 1049 true) ≥ 2
        finally
          withLaunchLock (owned.killAll #[name])

private def savedPane (name dir command : String := "") : String :=
  s!"pane\t{Linger.Import.Resurrect.encodeName name}\t0\t1\t:*\t0\ttitle\t:{dir}\t1\tsh\t:{command}\n"

private def Fixture.archive (f : Fixture) (captures : List (String × String)) :
    IO System.FilePath := do
  for tool in ["tar", "gzip"] do
    let observer ←
      withLaunchLock <|
          IO.Process.output { cmd := "/bin/sh", args := #["-c", s!"command -v {tool}"] }
    unless observer.exitCode == 0 && !observer.stdout.trimAscii.isEmpty do
      throw (IO.userError s!"{tool} is required for saved pane capture checks")
    let reader := f.root / "bin" / tool
    unless ← reader.pathExists do
      let linked ←
        withLaunchLock <|
            IO.Process.output
              { cmd := "ln", args := #["-s", observer.stdout.trimAscii.toString, reader.toString] }
      unless linked.exitCode == 0 do
        throw (IO.userError s!"could not install fixture archive reader: {linked.stderr}")
  let staging := f.root / "archive-source"
  IO.FS.createDirAll (staging / "pane_contents")
  for (name, content) in captures do
    let session := Linger.Import.Resurrect.encodeName name
    IO.FS.writeFile (staging / "pane_contents" / s!"pane-{session}:0.0") content
  let path := f.root / "pane_contents.tar.gz"
  let result ←
    withLaunchLock <|
        IO.Process.output
          { cmd := (f.root / "bin" / "tar").toString,
            args := #["-czf", path.toString, "-C", staging.toString, "./pane_contents"] }
  unless result.exitCode == 0 do
    throw (IO.userError s!"could not create fixture archive: {result.stderr}")
  return path

private def Fixture.nativeNames (f : Fixture) : IO (List String) := do
  let (rc, out, err) ← f.piped #["ls", "--porcelain"]
  unless rc == 0 do
    throw (IO.userError s!"native fixture listing failed: {err}")
  return (listingRecords out).filterMap fun fields =>
      if (fields.lookup "source").isSome then none else fields.lookup "name"

private def checkSaved (e : Env) (slug label : String) (body : Fixture → Env → IO Bool) : IO Unit :=
  check e s!"tmux-{slug}" label fun f => do
    let owned : Env := { e with dir := (f.root / "state").toString }
    let f := { f with env := f.env.push ("LINGER_DIR", some owned.dir) }
    try
      body f owned
    finally
      withLaunchLock
          (owned.killAll #["saved-first", "saved-chosen", "-saved-chosen", "never-create"])

private def Fixture.save (f : Fixture) : System.FilePath := f.root / ".tmux" / "resurrect" / "last"

private def Fixture.writeSave (f : Fixture) (text : String) : IO Unit := do
  IO.FS.createDirAll (f.root / ".tmux" / "resurrect")
  IO.FS.writeFile f.save text

private def savedChecks (e : Env) : IO Unit := do
  checkSaved e "cancel"
      "the chooser lists the latest save's panes as saved, and cancelling imports none" fun f _ =>
      do
      f.writeSave
          (savedPane "saved-first" f.root.toString ++ savedPane "saved-chosen" f.root.toString)
      withSession f #["attach"] fun s => do
          unless ← s.selected "saved-chosen" do
            return false
          let marked ← s.untilRow "(saved by tmux)"
          let before ← f.nativeNames
          s.text "\x03"
          let clean ← restored s 130
          return marked && before.isEmpty && clean && (← f.nativeNames).isEmpty
  checkSaved e "chosen"
      "the chooser attaches a chosen saved pane as a fresh shell in its exact cwd, runs no saved command and returns after detach"
      fun f owned => do
      let dir := f.root / "cwd 'literal' $HOME \"quoted\" 界"
      IO.FS.createDirAll dir
      let dir ← IO.FS.realPath dir
      let replayed := f.root / "saved-command-ran"
      let command := s!"printf replay >{quote replayed.toString}"
      f.writeSave
          (savedPane "saved-first" (f.root / "absent").toString command ++
            savedPane "saved-chosen" dir.toString command)
      withSession f #["attach"] fun s => do
          unless ← s.selected "saved-chosen" do
            return false
          let untouched := (← f.nativeNames).isEmpty
          s.text "\r"
          let attached ← clientsReach owned "saved-chosen" "1"
          unless attached do
            return false
          let cwdFile := f.root / "shell-cwd"
          let start ← s.mark
          s.text
              s!"\x15pwd -P >{quote cwdFile.toString}; printf 'saved-shell-%s\\n' \"$((20+22))\"\r"
          let shell ← s.until "saved-shell-42" start
          let cwd ← readText cwdFile
          let names ← f.nativeNames
          let start ← s.mark
          s.client.detach
          let returned ← s.selected "saved-chosen" start
          let detached ← clientsReach owned "saved-chosen" "0"
          s.text "\x03"
          let clean ← termiosRestored s 130
          IO.FS.writeFile (f.root / "selection-observation")
              s!"no-early-import={untouched}\nshell={shell}\ncwd={repr cwd}\nnames={repr names}\nreturned={returned}\ndetached={detached}\n"
          return untouched && shell && cwd == dir.toString ++ "\n" && names == ["saved-chosen"] &&
              returned &&
              detached &&
              clean &&
              !(← replayed.pathExists)
  checkSaved e "chosen-leading"
      "the chooser attaches a chosen saved pane whose name starts with - and returns after detach"
      fun f owned => do
      f.writeSave (savedPane "-saved-chosen" f.root.toString)
      withSession f #["attach"] fun s => do
          unless ← s.selected "-saved-chosen" do
            return false
          s.text "\r"
          let attached ← clientsReach owned "-saved-chosen" "1"
          unless attached do
            return false
          let start ← s.mark
          s.client.detach
          let returned ← s.selected "-saved-chosen" start
          s.text "\x03"
          return returned && (← termiosRestored s 130)
  checkSaved e "chosen-capture"
      "the chooser restores only the chosen pane's contents and metadata into a fresh shell"
      fun f owned => do
      let marker := f.root / "saved-command-ran"
      let command := s!"printf bad >{quote marker.toString}"
      f.writeSave
          (savedPane "saved-first" (f.root / "absent").toString command ++
            savedPane "saved-chosen" f.root.toString command ++
            "window\tlinger=saved-chosen\t0\t:Saved window\t1\t:*\t1234,80x12,0,0,1\toff\n")
      let archive ←
        f.archive
            [("saved-first", "unchosen old\nunchosen screen\n"),
              ("saved-chosen", "chosen old λ\nchosen saved screen\n")]
      IO.FS.rename archive (f.root / ".tmux" / "resurrect" / "pane_contents.tar.gz")
      withSession f #["attach"] fun s => do
          unless ← s.selected "saved-chosen" do
            return false
          s.text "\r"
          unless ← clientsReach owned "saved-chosen" "1" do
            return false
          let restoredScreen ← s.until "chosen saved screen"
          let history ← withLaunchLock (owned.out #["capture", "--history", "saved-chosen"])
          let savedCommand ← withLaunchLock (owned.info "saved-chosen" "tmux.saved-command")
          let capture ← withLaunchLock (owned.info "saved-chosen" "tmux.capture")
          let description ← withLaunchLock (owned.info "saved-chosen" "description")
          let start ← s.mark
          s.text "\x15printf 'capture-shell-%s\\n' ready\r"
          let shell ← s.until "capture-shell-ready" start
          let start ← s.mark
          s.client.detach
          let returned ← s.selected "saved-chosen" start
          s.text "\x03"
          return restoredScreen && has history "chosen old λ" && !has history "unchosen old" &&
              savedCommand == some command &&
              capture == some "saved" &&
              description == some "Saved window" &&
              shell &&
              returned &&
              (← termiosRestored s 130) &&
              (← f.nativeNames) == ["saved-chosen"] &&
              !(← marker.pathExists)

private def stoppedBy (f : Fixture) (args : Array String) (ready : String) (sig : UInt32) :
    IO (Bool × Bool × Option Reaped) := do
  let env ← Os.Checks.envWith (f.env.map fun (key, value) => (value.map (s!"{key}={·}")).getD key)
  let (pid, fd) ← withLaunchLock <| spawnPtyGuarded 80 12 "" f.manager args (env := some env)
  let c : Client := { pid, fd }
  try
    let shown ← IO.mkRef ByteArray.empty
    let up ← c.awaitText shown (hasText · ready)
    let mark := (← shown.get).size
    discard <| signalChild pid sig
    let handed ← c.awaitText shown (hasBytes · Linger.Selector.Picker.exitAnsi) (start := mark)
    let ended ← c.awaitEnding
    IO.FS.writeFile (f.root / "signal-observation")
        s!"ready={up}\nhanded-back={handed}\nended={repr ended}\n"
    return (up, handed, ended)
  finally
    c.bye (sendDetach := false)

private def signalChecks (e : Env) : IO Unit := do
  for (slug, sig) in [("sigterm", (15 : UInt32)), ("sighup", 1), ("sigint", 2)] do
    check e s!"chooser-{slug}"
        s!"a signal to linger's chooser hands its terminal back and then ends it ({slug})" fun f =>
        do
        let owned : Env := { e with dir := (f.root / "state").toString }
        let f := { f with env := f.env.push ("LINGER_DIR", some owned.dir) }
        let (up, handed, ended) ← stoppedBy f #["attach"] "Find or create a session" sig
        return up && handed && ended == some (.signaled sig.toUInt8)

private def startProgram (f : Fixture) (owned : Env) (name : String) : IO Bool := do
  let probe := s!"{quote f.self} --manager-probe session-program\n"
  for args in [#["start", name, "/bin/sh"], #["send", name, probe]] do
    let child ←
      withLaunchLock <|
          spawnGuarded
            { cmd := owned.bin, args, env := f.env, stdin := .null, stdout := .piped,
              stderr := .piped }
    let rc ← awaitChild child s!"linger {" ".intercalate args.toList} to end"
    if rc != 0 then
      throw (IO.userError s!"session program launch failed: {← child.stderr.readToEnd}")
  return ←
      await s!"the session program of {name} to start" do
          return (← numberFile (f.root / "session-program-pid")) > 0 &&
              has (← withLaunchLock (owned.out #["capture", name])) "MANAGER-PROGRAM-READY"

private def interruptEvidence (root : System.FilePath) (pid : Nat) : IO (List String) := do
  let table ←
    IO.Process.output
        { cmd := "/bin/sh",
          args :=
            #["-c",
              "s=$(ps -o ppid= -p \"$1\" | tr -d ' '); d=$(ps -o ppid= -p \"$s\" | tr -d ' '); " ++
                "ps -o pid,ppid,pgid,tpgid,stat,pending,blocked,ignored,caught,wchan,command -p \"$1,$s,$d\"",
              "sh", toString pid] }
  let report := root / "sample.txt"
  let stacks ←
    if !(← System.FilePath.pathExists "/usr/bin/sample") then
      pure ["no /usr/bin/sample on this host"]
    else
      let out ←
        IO.Process.output
            { cmd := "/usr/bin/sample", args := #[toString pid, "1", "-file", report.toString] }
      if out.exitCode != 0 then
        pure [s!"sample exited {out.exitCode}: {out.stderr.trimAscii.toString}"]
      else
        let rows := (lines (← readText report)).map (·.trimAscii.toString)
        let top := (rows.dropWhile (!·.startsWith "Sort by top of stack")).takeWhile (!·.isEmpty)
        pure (rows.filter (has · "Thread_") ++ top)
  let leaf := UInt32.ofNat pid
  let direct ←
    withPin leaf (ownIn [root.toString] leaf) fun held => do
        unless ← held.signal 2 do
          return false
        waitFor hangMs do
            return !(← held.alive)
  let told :=
    match direct with
    | some ended => s!"direct-sigint-ends-program={ended}"
    | none => "direct-sigint-unsent: the program is not the fixture's own"
  return (lines table.stdout).map ("ps " ++ ·) ++ stacks.map ("stack " ++ ·) ++ [told]

private def Session.stdout (s : Session) (mode : String) : IO ByteArray := do
  let _ ← s.until "MANAGER-EXIT:"
  if mode == "stdin-only" then
    return ← IO.FS.readBinFile (s.fixture.root / "stdout")
  let output ← s.output.get
  let some stop := findText output "\r\r\nMANAGER-EXIT:" | return output
  return output.extract 0 stop

private def colorChecks (e : Env) : IO Unit := do
  let xterm := some "xterm-256color"
  let cases :
    List (String × Option String × Option String × String × Linger.Display.Listing.Paint) :=
    [("colors", none, xterm, "both", .colors), ("no-color-empty", some "", xterm, "both", .colors),
      ("no-color-set", some "1", xterm, "both", .attributes),
      ("term-dumb", none, some "dumb", "both", .plain), ("term-unset", none, none, "both", .colors),
      ("term-empty", none, some "", "both", .colors),
      ("redirected", none, xterm, "stdin-only", .plain)]
  for verb in ["ls", "ls-pane"] do
    for (slug, noColor, term, mode, paint) in cases do
      let painted :=
        match paint with
        | .plain => "plain"
        | .attributes => "with its styles' attributes alone"
        | .colors => "in color"
      check e s!"color-{verb}-{slug}" s!"linger {verb} paints its listing {painted} ({slug})"
          fun f => do
          let state := f.root / "state"
          makeClosed state.toString
          if verb == "ls" then
            IO.FS.writeBinFile (state / "saved.ckpt")
                (Linger.Session.Checkpoint.saveBytes ⟨Vt.init 20 2, f.root.toString, [], none⟩)
          else
            f.writeSave (savedPane "saved" f.root.toString)
          let f := { f with env := f.env.push ("LINGER_DIR", some state.toString) }
          f.colorEnv noColor term
          let args := #["ls"]
          withSession f args
              (fun s => do
                let out ← s.stdout mode
                let clean ← termiosRestored s 0
                let style := paint.keep (some (Linger.Display.Status.style .resumable))
                let styled :=
                  match style with
                  | some params =>
                    hasBytes out (Linger.Display.Listing.sgr params) &&
                      sequenceCount out [0x1B] == 2
                  | none => !hasBytes out [0x1B]
                IO.FS.writeBinFile (f.root / "listing.out") out
                IO.FS.writeFile (f.root / "color-observation")
                    s!"exit-clean={clean}\nstyle={style}\nstyled={styled}\nescapes={sequenceCount out [0x1B]}\n"
                return clean && hasText out "saved" && styled)
              mode

private def startShell (f : Fixture) (owned : Env) (name : String) : IO Unit := do
  let child ←
    withLaunchLock <|
        spawnGuarded
          { cmd := owned.bin, args := #["start", name, "/bin/sh"], env := f.env, stdin := .null,
            stdout := .piped, stderr := .piped }
  let rc ← awaitChild child s!"linger start {name} to end"
  if rc != 0 then
    throw (IO.userError s!"linger start {name} failed: {← child.stderr.readToEnd}")

private def termChecks (e : Env) : IO Unit := do
  check e "term-dumb-refuses"
      "the chooser and an attach, writable or read-only, refuse on TERM=dumb and run nothing"
      fun f => do
      let refuses (f : Fixture) (args : Array String) (said : String) : IO Bool :=
        withSession f args fun s => do
          let clean ← termiosRestored s 1
          let line ← s.printed s!"linger: {said}\n"
          appendText (f.root / "refusal-observation")
              s!"{repr args}: exit-clean={clean} line={line}\n"
          return clean && line
      f.colorEnv none (some "dumb")
      let absent := f.root / "absent"
      let lone := { f with env := f.env.push ("LINGER_DIR", some absent.toString) }
      let mut ok := true
      for args in [#["attach"], #["attach", "--read-only"]] do
        ok := ok && (← refuses lone args Linger.Selector.Shell.needsEscapes)
      let unlisted := !(← absent.pathExists)
      let owned : Env := { e with dir := (f.root / "state").toString }
      let f := { f with env := f.env.push ("LINGER_DIR", some owned.dir) }
      let name := "dumb-held"
      try
        startShell f owned name
        for args in [#["attach", name], #["attach", "--read-only", name]] do
          ok := ok && (← refuses f args Linger.App.Api.attachNeedsEscapes)
        let unattached := (← withLaunchLock (owned.info name "clients")) == some "0"
        appendText (f.root / "refusal-observation")
            s!"namespace-unread={unlisted}\nno-client={unattached}\n"
        return ok && unlisted && unattached
      finally
        withLaunchLock (owned.killAll #[name])
  for (slug, term) in [("attach-term-unset", none), ("attach-term-empty", some "")] do
    check e slug
        s!"an attach runs with TERM {if term.isNone then "unset" else "empty"}, which says nothing of the terminal"
        fun f => do
        let owned : Env := { e with dir := (f.root / "state").toString }
        let f := { f with env := f.env.push ("LINGER_DIR", some owned.dir) }
        let name := "default-term"
        try
          startShell f owned name
          f.colorEnv none term
          withSession f #["attach", name] fun s => do
              let attached ← clientsReach owned name "1"
              s.client.detach
              let clean ← termiosRestored s 0
              let detached ← clientsReach owned name "0"
              appendText (f.root / "attach-observation")
                  s!"attached={attached}\nexit-clean={clean}\ndetached={detached}\n"
              return attached && clean && detached
        finally
          withLaunchLock (owned.killAll #[name])
  check e "home-unreadable"
      "the chooser refuses a HOME that is not UTF-8 before it draws or lists, and says so" fun f =>
      do
      let absent := f.root / "absent"
      let f :=
        { f with
          env := f.env.push ("LINGER_DIR", some absent.toString), manager := "/bin/sh",
          managerArgs :=
            #["-c", "HOME=\"$(printf '/\\377')\"; export HOME; exec \"$0\" \"$@\"", f.manager] }
      withSession f #["attach"] fun s => do
          let _ ← s.untilAny ["MANAGER-EXIT:", "\x1b"]
          if hasText (← s.output.get) "\x1b" then
            return false
          return (← termiosRestored s 1) &&
              (← s.printed s!"linger: {Linger.Os.Env.unreadableWhy "HOME"}\n") &&
              !(← absent.pathExists)

private def programChecks (e : Env) : IO Unit := do
  for (slug, key) in [("ctrl-c", "\x03"), ("escape", "\x1b")] do
    check e s!"program-survives-{slug}"
        s!"linger attach cancellation leaves the actual session program alive and responsive ({slug})"
        fun f => do
        let owned : Env := { e with dir := (f.root / "state").toString }
        let f := { f with env := f.env.push ("LINGER_DIR", some owned.dir) }
        let name := "program-survivor"
        try
          unless ← startProgram f owned name do
            return false
          let pid ← numberFile (f.root / "session-program-pid")
          let before ← withLaunchLock (owned.out #["ls", "--porcelain", "--", name])
          withPrompt f #["attach"] fun s => do
              unless ← s.selected name do
                return false
              let live := pid > 0 && (← alive (UInt32.ofNat pid))
              s.text key
              let clean ← restored s 130
              let survived := pid > 0 && (← alive (UInt32.ofNat pid))
              let challenge := s!"challenge-after-{slug}"
              let (sent, _, _) ← withLaunchLock (owned.cli #["send", name, challenge ++ "\n"])
              let answered ←
                await "the session program to answer the challenge" do
                    return (← readText (f.root / "session-program-response")) == challenge
              let detached := (← withLaunchLock (owned.info name "clients")) == some "0"
              IO.FS.writeFile (f.root / "survival-observation")
                  s!"pid={pid}\nalive-before={live}\nalive-after={survived}\nsend-exit={sent}\nanswered-after-cancel={answered}\nno-client={detached}\n"
              IO.FS.writeFile (f.root / "before-info") before
              IO.FS.writeFile (f.root / "after-info")
                  (← withLaunchLock (owned.out #["ls", "--porcelain", "--", name]))
              return clean && live && survived && sent == 0 && answered && detached
        finally
          let _ ← withLaunchLock (owned.cli #["send", name, "stop-program\n"])
          withLaunchLock (owned.killAll #[name])
  check e "attached-ctrl-c"
      "Ctrl-C still interrupts the attached foreground program and leaves its session shell usable"
      fun f => do
      let owned : Env := { e with dir := (f.root / "state").toString }
      let f := { f with env := f.env.push ("LINGER_DIR", some owned.dir) }
      let name := "attached-interrupt"
      let begin ← monotonicMs
      let observe (text : String) : IO Unit := do
        appendText (f.root / "interrupt-observation") s!"{(← monotonicMs) - begin} ms {text}\n"
      try
        unless ← startProgram f owned name do
          return false
        let pid ← numberFile (f.root / "session-program-pid")
        withPrompt f #["attach"] (cols := 400) (rows := 200) fun s => do
            unless ← s.selected name do
              return false
            s.text "\r"
            let attached ← clientsReach owned name "1"
            let live := pid > 0 && (← alive (UInt32.ofNat pid))
            observe
                s!"pid={pid} attached={attached} alive-before={live} info={repr (← withLaunchLock (owned.out #["ls", "--porcelain", "--", name]))}"
            unless attached && live do
              return false
            s.text "\x03"
            let interrupted ←
              s.await s!"the interrupted program {pid} to end" do
                  return !(← alive (UInt32.ofNat pid))
            observe s!"program-gone={interrupted}"
            unless interrupted do
              for line in ← interruptEvidence f.root pid do
                observe line
              return false
            let start ← s.mark
            s.text "printf 'attached-%s\\n' interrupt-ok\r"
            let shell ← s.until "attached-interrupt-ok" start
            observe s!"shell-responded={shell}"
            let start ← s.mark
            s.client.detach
            let returned ← s.prompt "" start
            observe s!"selector-returned={returned}"
            s.text "\x03"
            let clean ← termiosRestored s 130
            observe s!"terminal-restored={clean}"
            return interrupted && shell && returned && clean &&
                (← withLaunchLock (owned.info name "clients")) == some "0"
      finally
        observe
            s!"screen={repr (← withLaunchLock (owned.out #["capture", name]))} info={repr (← withLaunchLock (owned.out #["ls", "--porcelain", "--", name]))}"
        let _ ← withLaunchLock (owned.cli #["send", name, "stop-program\n"])
        withLaunchLock (owned.killAll #[name])

def run : IO UInt32 :=
  Env.suite "manager" fun e => do
    let e := { e with bin := (← IO.getEnv "MANAGER_TEST_LINGER").getD e.bin }
    let groups : List (String × (Env → IO Unit)) :=
      [("query", queryChecks), ("refresh-remote", refreshRemoteChecks), ("refresh", refreshChecks),
        ("refresh-slow", refreshSlowChecks), ("creation", creationChecks),
        ("refresh-keys", refreshKeyChecks), ("selection", selectionChecks), ("usage", usageChecks),
        ("default", defaultChecks), ("refresh-failure", refreshFailureChecks),
        ("input", inputChecks), ("failure", failureChecks), ("status", statusChecks),
        ("saved", savedChecks), ("search", searchChecks), ("color", colorChecks),
        ("real", realCheck), ("display", displayChecks), ("program", programChecks),
        ("signal", signalChecks), ("term", termChecks)]
    let notes ← IO.mkRef (#[] : Array String)
    let timed (name : String) (checks : Env → IO Unit) : IO (String × Nat) := do
      let start ← monotonicMs
      checks e
      return (name, (← monotonicMs) - start)
    parallel 4 (groups.map fun (name, checks) => timed name checks) fun
        | .error err => do
          recordFailure
          notes.modify (·.push s!"note: manager check group: {err}")
        | .ok (name, elapsed) => notes.modify (·.push s!"manager {name}: {elapsed} ms")
    (← IO.getStdout).flush
    for note in ← notes.get do
      IO.eprintln note

end Linger.App.Suites.Manager
