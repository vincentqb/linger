module

public import Verify.Harness
import Linger.App.WorldCode.Api
import Linger.App.CoreCode.Client
import Linger.Os.CoreCode.Env
import Linger.Session.CoreCode.Sockets

public section

namespace Linger.App.Suites.Api

open Verify.Harness
open Os.Shell

private def tell (report : String) (key value : String) : IO Unit := do
  let h ← IO.FS.Handle.mk report .append
  h.putStrLn s!"{key}\t{value}"

private def shows (bytes : ByteArray) (text : String) : Bool :=
  (String.fromUTF8? bytes).any (·.contains text)

private def endpoint : Os.Listen.Endpoint → String
  | .unix path true => s!"stream {path}"
  | .unix path false => s!"dgram {path}"
  | .tcp port => s!"tcp {port}"
  | .udp port => s!"udp {port}"

private def endpoints (all : List Os.Listen.Endpoint) : String :=
  " | ".intercalate ((all.map endpoint).toArray.qsort (· < ·)).toList

def probe (args : List String) : IO UInt32 := do
  let [dir, bin, report] := args | return 98
  let said ← IO.mkRef (#[] : Array String)
  let env : Linger.App.Api.Env :=
    { dirs := { sockets := dir, state := dir }, client := "api-probe", exe := bin,
      say := fun s => said.modify (·.push s.text) }
  let program := "printf 'api-ready\\n'; read line; printf 'got %s\\n' \"$line\"; exit 3"
  tell report "start" (reprStr (← Linger.App.Api.start env "api" "/bin/sh" ["-c", program]))
  let ready ←
    waitFor hangMs do
        return shows (← Linger.App.Api.capture env "api").2 "api-ready"
  tell report "ready" (if ready then "true" else s!"not within {hangMs} ms")
  tell report "listening" (endpoints (← Linger.App.Api.listening env))
  let early ← Linger.App.Api.list env (.named true ["api"])
  match early.shown with
  | .rows _ rows =>
    tell report "starter"
        (((rows.find? (·.lookup "name" == some "api")).bind (·.lookup "started_by")).getD "none")
  | _ =>
    tell report "starter" "no rows"
  tell report "send" (reprStr (← Linger.App.Api.send env "api" (.text "hello\r")))
  let captured ← IO.mkRef ""
  let got ←
    waitFor hangMs do
        let (found, bytes) ← Linger.App.Api.capture env "api"
        captured.set (reprStr found)
        return shows bytes "got hello"
  tell report "capture" (← captured.get)
  tell report "got" (if got then "true" else s!"not within {hangMs} ms")
  let listed ← Linger.App.Api.list env (.named true ["api"])
  match listed.shown with
  | .rows _ rows =>
    tell report "list" (reprStr listed.found)
    tell report "listed" (toString (rows.any (·.lookup "name" == some "api")))
  | _ =>
    tell report "list" "no rows"
  tell report "wait" (reprStr (← Linger.App.Api.wait env ["api"]))
  tell report "start2"
      (reprStr (← Linger.App.Api.start env "api2" "/bin/sleep" [toString (outlastMs / 1000)]))
  let due := (← monotonicMs) + 300
  tell report "late" (reprStr (← Linger.App.Api.wait env ["api2"] (some due)))
  tell report "kill" (reprStr (← Linger.App.Api.kill env "api2"))
  tell report "killed" (reprStr (← Linger.App.Api.wait env ["api2"]))
  tell report "ghost" (reprStr (← Linger.App.Api.detach env "ghost"))
  tell report "remote" (reprStr (← Linger.App.Api.detach env "x@far"))
  let toldDir := s!"{dir}/told"
  for d in [toldDir, s!"{toldDir}/names"] do
    IO.FS.createDirAll d
    chmod d 0o700
  IO.FS.writeFile s!"{toldDir}/names/blank" ""
  let quiet : Linger.App.Api.Env := { env with dirs := { sockets := toldDir, state := toldDir } }
  let heard ← IO.mkRef (#[] : Array String)
  let before := (← said.get).size
  let untold ← Linger.App.Api.list quiet (.every true false)
  untold.after
  tell report "untold" (reprStr untold.found)
  let told ←
    Linger.App.Api.list { quiet with tell := fun s => heard.modify (·.push s.text) }
        (.every true false)
  told.after
  tell report "told" (reprStr told.found)
  tell report "listsSaid" (toString ((← said.get).size - before))
  tell report "heard" (String.intercalate " | " (← heard.get).toList)
  tell report "watch" (reprStr (← Linger.App.Api.watch quiet "blank" fun _ => pure .done))
  tell report "said" (String.intercalate " | " (← said.get).toList)
  return 0

private def apiChecks (e : Env) : IO Unit := do
  let report := s!"{e.dir}/api.report"
  let wrong := s!"{e.dir}/wrong"
  IO.FS.createDirAll wrong
  let bins := s!"{e.dir}/bins"
  IO.FS.createDirAll bins
  let ran := s!"{e.dir}/ssh.ran"
  writeProgram s!"{bins}/ssh" s!"#!/bin/sh\n: > '{ran}'\nexit 0\n"
  let path := ((← IO.getEnv "PATH").getD "/usr/bin:/bin")
  let child ←
    spawnGuarded
        { cmd := (← IO.appPath).toString, args := #["--api-probe", e.dir, e.bin, report],
          stdin := .null, stdout := .piped, stderr := .piped,
          env :=
            e.procEnv ++
              #[("LINGER_DIR", some wrong), ("XDG_RUNTIME_DIR", some wrong),
                ("XDG_STATE_HOME", some wrong), ("HOME", some wrong),
                ("PATH", some s!"{bins}:{path}")] }
  let out ← IO.asTask child.stdout.readToEnd Task.Priority.dedicated
  let err ← child.stderr.readToEnd
  let rc ← child.wait
  let out ← IO.ofExcept out.get
  let found := tabRecords (← IO.FS.readFile report)
  let said (key : String) := (found.find? (·.1 == key)).map (·.2)
  expect (rc == 0 && out.isEmpty && err.isEmpty)
      s!"the API writes nothing to standard output or standard error (rc={rc}, {out.length} and \
        {err.length} bytes)"
  let (lsRc, ls, _) ← e.cli #["ls", "--porcelain", "api"]
  expect
      (said "start" == some "Linger.App.Api.Found.done" && said "ready" == some "true" &&
        lsRc == 0 &&
        has ls "\"name\":\"api\"" &&
        (← System.FilePath.readDir wrong).isEmpty)
      s!"start finds done, in the namespace the caller names and not LINGER_DIR's ({said "start"}, \
        ready {said "ready"})"
  expect (said "listening" == some (endpoints (Linger.Session.listens e.dir "api")))
      s!"linger's processes listen on the session's socket, its keyboard and its notifications' \
        socket alone, on no IP port ({said "listening"})"
  expect
      (said "send" == some "Linger.App.Api.Found.done" && said "got" == some "true" &&
        said "capture" == some "Linger.App.Api.Found.done")
      s!"send delivers the input, and capture's bytes show the program read it ({said "send"}, \
        got {said "got"})"
  expect
      (said "list" == some "Linger.App.Api.Found.done" && said "listed" == some "true" &&
        said "starter" == some "api-probe")
      s!"ls gives the session's record, whose started_by is the name the API's caller gives ({said "list"}, {said "starter"})"
  expect
      (said "wait" ==
        some
          "Linger.App.Api.Found.ended (Linger.Session.Ending.program (Linger.Session.Outcome.exited 3))")
      s!"wait finds how the program ended ({said "wait"})"
  expect
      (said "start2" == some "Linger.App.Api.Found.done" &&
        said "late" == some "Linger.App.Api.Found.late")
      s!"a wait the Lean caller gives a deadline finds late, the session running ({said "late"})"
  expect
      (said "kill" == some "Linger.App.Api.Found.done" &&
        said "killed" ==
          some
            "Linger.App.Api.Found.ended (Linger.Session.Ending.program (Linger.Session.Outcome.signaled 1))")
      s!"kill finds done once the session has ended ({said "kill"}, {said "killed"})"
  expect
      (said "ghost" == some "Linger.App.Api.Found.missing" &&
        (said "said").any (has · "no session 'ghost'"))
      s!"what the API says goes to its caller ({said "ghost"}, {said "said"})"
  expect
      (said "remote" == some "Linger.App.Api.Found.refused" && !(← System.FilePath.pathExists ran))
      s!"a remote target with no transport passed is refused, and no transport runs \
        ({said "remote"})"
  let blank := (Linger.App.client.unresolved "blank" s!"{e.dir}/told" (.empty "blank")).2
  expect
      (said "untold" == some "Linger.App.Api.Found.done" &&
        said "told" == some "Linger.App.Api.Found.done" &&
        said "listsSaid" == some "0" &&
        said "heard" == some blank)
      s!"what a listing's sweep tells goes to a caller that takes it, through tell, and to no one \
        by default ({said "untold"}, {said "told"}, said {said "listsSaid"}, heard {said "heard"})"
  expect (said "watch" == some "Linger.App.Api.Found.refused" && (said "said").any (has · blank))
      s!"a watch of a name whose names entry holds no session ID refuses it, saying why to the \
        caller ({said "watch"}, {said "said"})"

private def octal (mode : UInt32) : String := String.ofList (Nat.toDigits 8 mode.toNat)

private def accessChecks (e : Env) : IO Unit := do
  let dir := s!"{e.dir}/access"
  let cli (args : Array String) : IO UInt32 := do
    let out ←
      outputGuarded
          { cmd := "/bin/sh", args := #["-c", "umask 0; exec \"$0\" \"$@\"", e.bin] ++ args,
            env := e.procEnv ++ #[("LINGER_DIR", some dir)] }
    return out.exitCode
  let started ← cli #["start", "first", "/bin/sh", "-c", "sleep 30"]
  let renamed ← cli #["rename", "first", "moved"]
  let again ← cli #["start", "first", "/bin/sh", "-c", "exit 0"]
  let waited ← cli #["wait", "first"]
  let found ←
    IO.Process.output
        { cmd := "find",
          args :=
            #[dir, "(", "(", "-type", "d", "!", "-perm", octal Linger.Os.Env.dirMode, ")", "-o",
              "(", "-type", "f", "!", "-perm", octal Linger.Os.Env.fileMode, ")", ")", "-print"] }
  let moved ← System.FilePath.pathExists s!"{dir}/names/moved"
  expect
      (started == 0 && renamed == 0 && again == 0 && waited == 0 && moved && found.stdout.isEmpty)
      s!"linger makes each directory {octal Linger.Os.Env.dirMode} and writes each file \
        {octal Linger.Os.Env.fileMode}, whatever the umask (start {started}, rename {renamed}, \
        start {again}, wait {waited}, entry {moved}; other modes: \
        {" ".intercalate (((found.stdout.splitOn "\n").filter (!·.isEmpty)).map (·.replace dir "."))})"

def run :
    IO UInt32 := Env.suite "api" fun e => do
    try
      apiChecks e
      accessChecks e
    finally
      e.endSessions

end Linger.App.Suites.Api
