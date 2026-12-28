module

public import Verify.Harness
import Terminal.CoreCode.Mediation
import Linger.Terminal.Suites.Conform

public section

/-! # Linger.Terminal.Suites.Mediation — the bounded terminal mediator, with 0, 1 and 2 clients

The probe is an ordinary foreground pty program, not a shell detector. It puts its
tty in raw mode, emits one query and a sentinel the mediator answers after it, and records
exactly what it reads back before the sentinel's reply. The same
probe runs with zero, one and two presentation clients, which is what makes the
reply stream ROSTER-INDEPENDENT the thing under test: the mediator answers the
child, and a query is never a broadcast.

THE PROBE IS THIS BINARY. `suites --probe <result> <ready> <trigger> <finish>` is dispatched by
`Verify.Main.main` into `probe` below, so the same executable is both harness and pty
program. It has to run on the FAR side: the query leaves the session's own tty and
the reply arrives there; nothing outside the pty can observe either. `Linger.Session.Suites.Resume`
reuses the same child-mode pattern for its winsize probe. The result file is
`k<TAB>v` records read by the harness's own parser, published by rename; the reply
travels as raw bytes in `<result>.reply`, written before it.

WHAT IS DERIVED, AND WHAT CANNOT BE:

* the query is `Render.csiPlain 0x63` and the expected reply is what the mediator
  ITSELF answers for it (`Mediation.feed`), not a copied byte literal. The
  tie cannot go vacuous: a query that stopped being owned collapses the
  expectation to `[]`, which the probe's non-empty reply then fails;
* the hostile XTGETTCAP request is built from the mediator's own framing, and its
  expected answer is what the mediator answers that request with (`Stream.dcsReply`
  over its payload) — the emitter performing its own filtering. The CR/LF check is
  deliberately NOT derived: it is about the bytes that actually reached the child,
  which is exactly the half `feed_replies_noNl` cannot see;
* the queries a client's terminal would answer from what it keeps for its user, the
  clipboard, title and colour queries, are literals, spelled as leanvim and other programs
  send them, beside a clipboard write: with two clients attached, neither receives a query
  nor does the program read a reply, and both receive the write;
* the stable child profile's `TERM_PROGRAM_VERSION` is derived: the process's `programEnv`,
  the environment `Daemon.serve` starts the program with, and this check both read
  `Mediation.versionNumber`. `TERM=xterm-256color`, `COLORTERM=truecolor` and
  `TERM_PROGRAM=linger` are literals here, as the headline `environment_exact`
  (`Challenge.lean`, part 5) states them. -/

namespace Linger.Terminal.Suites.Mediation

open Verify.Harness
open Os.Shell
open Terminal.Render (csiPlain escSeq)
open Terminal.Mediation (STFinal)

/-! ## The queries, and what the mediator itself says they answer -/

/-- DA1, `CSI c`, spelled with the emitter's own CSI constructor. -/
def da1Query : List UInt8 := csiPlain 0x63

/-- The hostile XTGETTCAP request's payload: `54` (a hex capability name) CR
`;id>x` CR — the CRs are the injection primitive.

linger writes query replies into the child's OWN input (`Session.step .ptyOut →
.writePty`), and the request is untrusted child output: a `cat` of a hostile file,
an ssh stream, a log tail. A raw echo of a payload carrying a CR let that output
run a command, because on a cooked-mode tty the CR commits the line. -/
def evilPayload : List UInt8 := "54\r;id>x\r".toUTF8.toList

/-- …and the request around it, framed the way the mediator frames its own: DCS,
the `+q` that takes the scanner from a DCS's head (`Scan.dcsHead`) to the request it
holds (`Scan.dcs`), the payload, ST. -/
def evilQuery : List UInt8 := escSeq 0x50 ++ [0x2B, 0x71] ++ evilPayload ++ escSeq STFinal

/-- The queries a client's terminal would answer from what it keeps for its user, as programs
send them: leanvim's clipboard query `OSC 52 ; c ; ?` with ST, the same with no selection and
BEL, the title report `CSI 21 t` and a palette query `OSC 4 ; 1 ; ?`. -/
def keptQueries : List (List UInt8) :=
  [escSeq 0x5D ++ "52;c;?".toUTF8.toList ++ escSeq STFinal,
    escSeq 0x5D ++ "52;;?".toUTF8.toList ++ [0x07], escSeq 0x5B ++ "21t".toUTF8.toList,
    escSeq 0x5D ++ "4;1;?".toUTF8.toList ++ [0x07]]

/-- A clipboard write, `OSC 52 ; c ; <base64 of linger-clip>` with ST, as leanvim writes one. -/
def clipboardWrite : List UInt8 :=
  escSeq 0x5D ++ "52;c;bGluZ2VyLWNsaXA=".toUTF8.toList ++ escSeq STFinal

/-- What the mediator answers the program with for the request `q`, read out of the mediator
itself (`Mediation.feed`) rather than copied from the test that used to spell it: nothing for a
request it does not own. The `Vt` is only the cursor sampler for CPR and the geometry for
`CSI 18 t`; DA1's row does not look at it, so any well-formed one will do. -/
def mediatorAnswer (q : List UInt8) : List UInt8 :=
  (Terminal.Mediation.feed (Terminal.Vt.Vt.init 80 24) .ground q).replies

private def da1Expected : List UInt8 := mediatorAnswer da1Query

/-- The status report, `CSI 5 n`, which the probe sends after its query: the mediator answers it
itself, after whatever it answers the query with, so its reply ends the probe's reading without
a quiet interval, which load could stretch or cut. -/
def sentinelQuery : List UInt8 := escSeq 0x5B ++ "5n".toUTF8.toList

/-- What the mediator answers the sentinel with, read out of the mediator (`mediatorAnswer`). -/
def sentinelReply : List UInt8 := mediatorAnswer sentinelQuery

/-- The XTGETTCAP answer, as the mediator answers the request (`mediatorAnswer`), from the
emitter that does the filtering (`Stream.dcsReply`). Every capability is answered negatively with
the requested name echoed back, filtered to the legal alphabet — so this value is
`ESC P 0 + r 5 4 ; d ESC \`, and the dropped bytes are precisely the CRs. -/
def evilExpected : List UInt8 := mediatorAnswer evilQuery

/-- The first `$PATH` entry holding `name`. Existence rather than `X_OK` — the only
caller is a "is fish installed at all" gate, and a non-executable file called
`fish` on `PATH` is not a case worth a syscall. -/
def whichBin (name : String) : IO (Option String) := do
  let path := (← IO.getEnv "PATH").getD ""
  for d in path.splitOn ":" do
    if d.isEmpty then
      continue
    let p := (System.FilePath.mk d) / name
    if ← p.pathExists then
      return some p.toString
  return none

/-! ## The child side -/

/-- Ask one terminal query and persist the observed reply.

Raw mode first, so nothing is echoed and the reply is not line-buffered; the query
goes out with `writeAll` on fd 1 rather than `IO.print`, because a buffered write
would not reach the pty until flush. The sentinel follows it (`sentinelQuery`): the mediator
answers in order, so the reply, a duplicate included, is what comes before the sentinel's.
After its last line, `PROBE-DONE`, the probe stays until the harness has read what its clients
received (`finishPath`). Every failure is surfaced to the parent through the result file — an
exception here would otherwise look identical to a mediator that never answered. -/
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
    -- the reply's exact bytes, then one `k<TAB>v` record per fact (an ABSENT variable
    -- writes no record), published by rename so the parent never reads a partial file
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

/-! ## The parent side -/

/-- What one case observed. -/
structure Case where
  /-- The bytes the probe read back after its query. -/
  reply : List UInt8 := []
  /-- `TERM` as the probe saw it. -/
  term : Option String := none
  /-- `COLORTERM` as the probe saw it. -/
  colorTerm : Option String := none
  /-- `TERM_PROGRAM` as the probe saw it. -/
  termProgram : Option String := none
  /-- `TERM_PROGRAM_VERSION` as the probe saw it. -/
  termVersion : Option String := none
  /-- What each presentation client received after the query, in attach order. -/
  clientOut : List ByteArray := []
  /-- Why the case produced nothing, if it did. It goes to stderr, which the suite
  log keeps without counting it as a check. -/
  err : Option String := none

/-- One case: a session whose child IS the probe, `clients` presentation clients
attached to it, and the query fired only once they are all in place. -/
def runCase (e : Env) (index clients : Nat) (inheritedTerm : Option String)
    (query : Option String := none) : IO Case := do
  let name := s!"term-{index}-{clients}"
  let caseDir := (System.FilePath.mk e.dir) / name
  IO.FS.createDirAll caseDir
  let result := (caseDir / "result").toString
  let ready := (caseDir / "ready").toString
  let trigger := (caseDir / "trigger").toString
  let finish := (caseDir / "finish").toString
  -- The DAEMON's environment, which the child inherits but for the variables
  -- `Start.programEnv` sets. In `("TERM", inheritedTerm)`, `some v` sets it and `none`
  -- REMOVES it, which is what case 0 needs; `COLORTERM` goes with it, as `24bit` or absent.
  let mut env :=
    e.procEnv ++
      #[("TERM_PROGRAM", some "inherited-program"), ("TERM_PROGRAM_VERSION", some "9.9.9"),
        ("TERM", inheritedTerm), ("COLORTERM", inheritedTerm.map fun _ => "24bit")]
  if let some q := query then
    env := env.push ("PROBE_QUERY", some q)
  -- `__daemon` directly rather than `attach`, because the child has to be the probe and not a
  -- shell; this is the argv `spawnDaemon` itself builds for the command line, once the request's
  -- wait lock is held and its ticket made (`standFor`). The session's directory is the home, where
  -- the daemon starts too.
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
      -- the initial restore, past which the client is in the daemon's roster
      let _ ← cl.awaitFrame s!"the attach to {name} to draw its first frame"
    IO.FS.writeFile (System.FilePath.mk trigger) "go"
    if !(← await s!"the probe of {name} to answer" (System.FilePath.pathExists result)) then
      c := { c with err := some "probe did not answer" }
    else
      let txt ← IO.FS.readFile (System.FilePath.mk result)
      let recs := tabRecords txt
      let field := fun (k : String) => (recs.find? (·.1 == k)).map (·.2)
      let mut outs : List ByteArray := []
      -- the program's output reaches a client in order, so once its last line has, whatever of
      -- its queries a client was given came before it
      for cl in cls do
        let o ← IO.mkRef ByteArray.empty
        let _ ←
          cl.awaitText o (hasText · "PROBE-DONE") (what :=
              s!"a client of {name} to receive PROBE-DONE")
        outs := outs ++ [← o.get]
      IO.FS.writeFile (System.FilePath.mk finish) "done"
      -- an error record comes without a reply file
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
      -- the daemon exits when its child does (`.childExited` → `.exit`), so this
      -- is a wait and not a kill
      if (← waitProcess daemon hangMs).isNone then
        IO.eprintln s!"note: daemon '{name}' still running after the probe answered"
  -- cleanup, whatever happened above: reap the daemon, signalling it first if it
  -- is still running. The wait above may already have reaped it, which
  -- `reapOrKill` treats as finished rather than as an error.
  reapOrKill daemon 2000
  for cl in cls do
    cl.bye (sendDetach := false) -- close + reap; no detach key
  return c

/-- The mediator suite: owned queries are answered to the child alone, with zero, one and two
presentation clients attached. -/
def run : IO UInt32 :=
  Env.suite "terminal" fun e => do
    Linger.Terminal.Suites.Conform.checks
    -- REP: a client repeats what linger repeats, whatever its own terminal drew last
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
    -- zero, one and two presentation clients — and a different inherited `TERM`
    -- each time, with none at all in the first, so the override is exercised from
    -- three different starting environments
    let plan : List (Nat × Nat × Option String) :=
      [(0, 0, none), (1, 1, some "xterm-kitty"), (2, 2, some "screen")]
    let mut cases : List (Nat × Case) := []
    for (index, clients, inherited) in plan do
      let c ← runCase e index clients inherited
      cases := cases ++ [(clients, c)]
    for (clients, data) in cases do
      if let some err := data.err then
        IO.eprintln s!"note: probe case with {clients} client(s): {err}"
      -- equality, not "contains": a duplicate reply is the failure this is for
      expect (data.reply == da1Expected)
          s!"DA1 progresses with {clients} client(s), exactly one reply"
      -- `TERM`, `COLORTERM` and `TERM_PROGRAM` are literals, as `runs_what_was_asked` states
      -- them; the version is derived. See the module docstring
      expect
          (data.term == some "xterm-256color" && data.colorTerm == some "truecolor" &&
            data.termProgram == some "linger" &&
            data.termVersion == some Terminal.Mediation.versionNumber)
          s!"stable child terminal profile with {clients} client(s)"
      if clients != 0 then
        -- nested a level deeper on purpose: with nobody attached there is no client
        -- stream to make a claim about. `scripts/verify.sh`'s exact check count is what
        -- stops this arm silently going empty and still printing `FAILURES: 0`.
        let outs := data.clientOut
        expect
            (outs.length == clients && outs.all (fun o => hasText o "PROBE-DONE") &&
              outs.all (fun o => !hasBytes o da1Query))
            s!"owned query hidden while ordinary output reaches {clients} client(s)"
    expect (cases.map (·.2.reply) == List.replicate 3 da1Expected)
        "reply stream is roster-independent"
    -- XTGETTCAP reply injection: the reply must carry no line terminator. Payload:
    -- 54 (hex '5','4') CR ; i d > x CR — the CRs are the injection primitive.
    let inj ← runCase e 9 0 none (String.fromUTF8? (ByteArray.mk evilQuery.toArray))
    let ir := inj.reply
    if let some err := inj.err then
      IO.eprintln s!"note: XTGETTCAP probe case: {err}"
    expect (!ir.isEmpty && !ir.contains 0x0D && !ir.contains 0x0A)
        "XTGETTCAP reply carries no CR/LF (no command injection)"
    -- non-vacuity: linger did answer the query, and with the exact filtered negative
    -- reply the mediator gives for this request — a prefix rather than
    -- equality, so a trailing byte from elsewhere in the stream does not decide it.
    expect (ir.take evilExpected.length == evilExpected)
        "XTGETTCAP still answered (filtered negative reply reached the child)"
    -- What a client's terminal keeps for its user is nobody's to give a program: the clipboard,
    -- title and colour queries reach no client and get no reply, while a clipboard write, which
    -- the same bytes frame, reaches every client unchanged.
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
    -- The original regression: an interactive fish must consume a command before
    -- any client attaches. This is required coverage, so an environment without
    -- fish fails instead of converting the missing check into a counted pass.
    let some fish ←
      whichBin "fish" | throw (IO.userError "fish is required for the detached-command regression")
    let marker := ((System.FilePath.mk e.dir) / "fish-command-ran").toString
    let fishEnv : Array (String × Option String) :=
      #[("SHELL", some fish), ("TERM", some "inherited-fish-term")]
    -- fish's first interactive start in a cache without its generated completions scans the man
    -- pages for them in the background, which is no part of what this checks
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
