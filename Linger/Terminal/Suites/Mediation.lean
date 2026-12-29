module

public import Verify.Harness
import Terminal.CoreCode.Mediation
import Linger.Terminal.Suites.Conform

public section

namespace Linger.Terminal.Suites.Mediation

open Verify.Harness
open Os.Shell
open Terminal.Render (csiPlain escSeq)
open Terminal.Mediation (STFinal)

def da1Query : List UInt8 := csiPlain 0x63

def evilPayload : List UInt8 := "54\r;id>x\r".toUTF8.toList

def evilQuery : List UInt8 := escSeq 0x50 ++ [0x2B, 0x71] ++ evilPayload ++ escSeq STFinal

def keptQueries : List (List UInt8) :=
  [escSeq 0x5D ++ "52;c;?".toUTF8.toList ++ escSeq STFinal,
    escSeq 0x5D ++ "52;;?".toUTF8.toList ++ [0x07], escSeq 0x5B ++ "21t".toUTF8.toList,
    escSeq 0x5D ++ "4;1;?".toUTF8.toList ++ [0x07]]

def clipboardWrite : List UInt8 :=
  escSeq 0x5D ++ "52;c;bGluZ2VyLWNsaXA=".toUTF8.toList ++ escSeq STFinal

def mediatorAnswer (q : List UInt8) : List UInt8 :=
  (Terminal.Mediation.feed (Terminal.Vt.Vt.init 80 24) .ground q).replies

private def da1Expected : List UInt8 := mediatorAnswer da1Query

def sentinelQuery : List UInt8 := escSeq 0x5B ++ "5n".toUTF8.toList

def sentinelReply : List UInt8 := mediatorAnswer sentinelQuery

def evilExpected : List UInt8 := mediatorAnswer evilQuery

def whichBin (name : String) : IO (Option String) := do
  let path := (← IO.getEnv "PATH").getD ""
  for d in path.splitOn ":" do
    if d.isEmpty then
      continue
    let p := (System.FilePath.mk d) / name
    if ← p.pathExists then
      return some p.toString
  return none

def probe (resultPath readyPath triggerPath finishPath : String) : IO UInt32 := do
  try
    if sentinelReply.isEmpty then
      throw (IO.userError "the mediator does not answer the sentinel query itself")
    let _ ← termRaw stdinFd
    IO.FS.writeFile (System.FilePath.mk readyPath) "ready"
    unless (← waitFor hangMs (System.FilePath.pathExists triggerPath)) do
      throw (IO.userError s!"the trigger did not come within {hangMs} ms")
    let query := ((← IO.getEnv "PROBE_QUERY").map (·.toUTF8.toList)).getD da1Query
    writeAll stdoutFd (ByteArray.mk (query ++ sentinelQuery).toArray)
    let deadline := (← monotonicMs) + hangMs
    let mut got := ByteArray.empty
    let mut ended := false
    while (findBytes got sentinelReply).isNone && !ended && (← monotonicMs) < deadline do
      let revs ← poll #[stdinFd] #[POLLIN] 100
      if revs[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0 then
        match ← read stdinFd 4096 with
        | none =>
          ended := true
        | some bs =>
          if bs.isEmpty then
            ended := true
          else
            got := got ++ bs
    let some answered := findBytes got sentinelReply
      | throw (IO.userError s!"the sentinel's reply did not come within {hangMs} ms")
    let reply := got.toList.take answered
    IO.FS.writeBinFile s!"{resultPath}.reply" (ByteArray.mk reply.toArray)
    let mut txt := ""
    for k in ["TERM", "COLORTERM", "TERM_PROGRAM", "TERM_PROGRAM_VERSION"] do
      match ← IO.getEnv k with
      | some v =>
        txt := txt ++ s!"{k}\t{v}\n"
      | none =>
        pure ()
    IO.FS.writeFile s!"{resultPath}.tmp" txt
    IO.FS.rename s!"{resultPath}.tmp" resultPath
    writeAll stdoutFd "\r\nPROBE-DONE\r\n".toUTF8
    let _ ← waitFor hangMs (System.FilePath.pathExists finishPath)
    return 0
  catch err =>
    IO.FS.writeFile s!"{resultPath}.tmp" s!"error\t{err}\n"
    IO.FS.rename s!"{resultPath}.tmp" resultPath
    return 1

structure Case where
  reply : List UInt8 := []
  term : Option String := none
  colorTerm : Option String := none
  termProgram : Option String := none
  termVersion : Option String := none
  clientOut : List ByteArray := []
  err : Option String := none

def runCase (e : Env) (index clients : Nat) (inheritedTerm : Option String)
    (query : Option String := none) : IO Case := do
  let name := s!"term-{index}-{clients}"
  let caseDir := (System.FilePath.mk e.dir) / name
  IO.FS.createDirAll caseDir
  let result := (caseDir / "result").toString
  let ready := (caseDir / "ready").toString
  let trigger := (caseDir / "trigger").toString
  let finish := (caseDir / "finish").toString
  let mut env :=
    e.procEnv ++
      #[("TERM_PROGRAM", some "inherited-program"), ("TERM_PROGRAM_VERSION", some "9.9.9"),
        ("TERM", inheritedTerm), ("COLORTERM", inheritedTerm.map fun _ => "24bit")]
  if let some q := query then
    env := env.push ("PROBE_QUERY", some q)
  let probeBin ← IO.appPath
  let waiting ← standFor (caseDir / "report").toString
  let daemon ←
    spawnGuarded
        { cmd := e.bin, env := env, cwd := some e.home,
          args :=
            #["__daemon", (caseDir / "report").toString, name, name, e.home, "cli",
              probeBin.toString, "--probe", result, ready, trigger, finish],
          stdout := .null, stderr := .null }
  let mut c : Case := {}
  let mut cls : Array Client := #[]
  let probing ←
    try
      await s!"the probe of {name} to be ready" (System.FilePath.pathExists ready)
    finally
      closeEverywhere waiting
  if !probing then
    c := { c with err := some "probe did not become ready" }
  else
    for _ in [0:clients] do
      let cl ← e.spawn #["attach", name] 80 24
      cls := cls.push cl
      let _ ← cl.awaitFrame s!"the attach to {name} to draw its first frame"
    IO.FS.writeFile (System.FilePath.mk trigger) "go"
    if !(← await s!"the probe of {name} to answer" (System.FilePath.pathExists result)) then
      c := { c with err := some "probe did not answer" }
    else
      let txt ← IO.FS.readFile (System.FilePath.mk result)
      let recs := tabRecords txt
      let field := fun (k : String) => (recs.find? (·.1 == k)).map (·.2)
      let mut outs : List ByteArray := []
      for cl in cls do
        let o ← IO.mkRef ByteArray.empty
        let _ ←
          cl.awaitText o (hasText · "PROBE-DONE") (what :=
              s!"a client of {name} to receive PROBE-DONE")
        outs := outs ++ [← o.get]
      IO.FS.writeFile (System.FilePath.mk finish) "done"
      let replyPath := s!"{result}.reply"
      let reply ←
        if ← System.FilePath.pathExists replyPath then
          pure (← IO.FS.readBinFile replyPath).toList
        else
          pure []
      c :=
        { reply, term := field "TERM", colorTerm := field "COLORTERM",
          termProgram := field "TERM_PROGRAM", termVersion := field "TERM_PROGRAM_VERSION",
          clientOut := outs, err := field "error" }
      if (← waitProcess daemon hangMs).isNone then
        IO.eprintln s!"note: daemon '{name}' still running after the probe answered"
  reapOrKill daemon 2000
  for cl in cls do
    cl.bye (sendDetach := false)
  return c

def run : IO UInt32 :=
  Env.suite "terminal" fun e => do
    Linger.Terminal.Suites.Conform.checks
    let held := (Terminal.Vt.Vt.init 4 2).feed [0x61]
    let rep (n : Nat) : List UInt8 := Terminal.Vt.Ref.Seq.bytes (.rep n)
    let repeated := Terminal.Mediation.feed held .ground (rep 3)
    let once := Terminal.Mediation.feed held .ground (rep 1)
    let wrapped := Terminal.Mediation.feed held .ground (rep 6)
    let nothing := Terminal.Mediation.feed (held.feed [0x7F]) .ground (rep 3)
    expect
        (repeated.visible == [0x61] ++ rep 2 && once.visible == [0x61] &&
          wrapped.visible == [0x61] ++ rep 2 ++ [0x61] ++ rep 2 &&
          nothing.visible.isEmpty)
        "the mediator sends a REP linger acts on as, for each row it takes, the character linger repeats and a REP of one fewer than its prints there, and withholds a REP with nothing to repeat"
    let plan : List (Nat × Nat × Option String) :=
      [(0, 0, none), (1, 1, some "xterm-kitty"), (2, 2, some "screen")]
    let mut cases : List (Nat × Case) := []
    for (index, clients, inherited) in plan do
      let c ← runCase e index clients inherited
      cases := cases ++ [(clients, c)]
    for (clients, data) in cases do
      if let some err := data.err then
        IO.eprintln s!"note: probe case with {clients} client(s): {err}"
      expect (data.reply == da1Expected)
          s!"DA1 progresses with {clients} client(s), exactly one reply"
      expect
          (data.term == some "xterm-256color" && data.colorTerm == some "truecolor" &&
            data.termProgram == some "linger" &&
            data.termVersion == some Terminal.Mediation.versionNumber)
          s!"stable child terminal profile with {clients} client(s)"
      if clients != 0 then
        let outs := data.clientOut
        expect
            (outs.length == clients && outs.all (fun o => hasText o "PROBE-DONE") &&
              outs.all (fun o => !hasBytes o da1Query))
            s!"owned query hidden while ordinary output reaches {clients} client(s)"
    expect (cases.map (·.2.reply) == List.replicate 3 da1Expected)
        "reply stream is roster-independent"
    let inj ← runCase e 9 0 none (String.fromUTF8? (ByteArray.mk evilQuery.toArray))
    let ir := inj.reply
    if let some err := inj.err then
      IO.eprintln s!"note: XTGETTCAP probe case: {err}"
    expect (!ir.isEmpty && !ir.contains 0x0D && !ir.contains 0x0A)
        "XTGETTCAP reply carries no CR/LF (no command injection)"
    expect (ir.take evilExpected.length == evilExpected)
        "XTGETTCAP still answered (filtered negative reply reached the child)"
    let kept ←
      runCase e 10 2 none
          (String.fromUTF8? (ByteArray.mk (keptQueries.flatten ++ clipboardWrite).toArray))
    if let some err := kept.err then
      IO.eprintln s!"note: kept-query probe case: {err}"
    expect
        (kept.err.isNone && kept.reply.isEmpty && kept.clientOut.length == 2 &&
          kept.clientOut.all fun o =>
            hasText o "PROBE-DONE" && keptQueries.all fun q => !hasBytes o q)
        "clipboard, title and colour queries reach neither of 2 clients and get no reply"
    expect (kept.clientOut.length == 2 && kept.clientOut.all (hasBytes · clipboardWrite))
        "a clipboard write reaches both clients unchanged"
    let some fish ←
      whichBin "fish" | throw (IO.userError "fish is required for the detached-command regression")
    let marker := ((System.FilePath.mk e.dir) / "fish-command-ran").toString
    let fishEnv : Array (String × Option String) :=
      #[("SHELL", some fish), ("TERM", some "inherited-fish-term")]
    if let some cache := e.homeEnv.toList.lookup "XDG_CACHE_HOME" then
      IO.FS.createDirAll ((System.FilePath.mk cache) / "fish" / "generated_completions")
    e.typeInEnv fishEnv "fish-regression" #["printf", "ok", ">", marker]
    expect
        (←
          await "fish to run the command typed before any attach"
              (System.FilePath.pathExists marker))
        "fish regression: detached command executes before attach"
    let _ ← e.cliEnv fishEnv #["kill", "fish-regression"]

end Linger.Terminal.Suites.Mediation
