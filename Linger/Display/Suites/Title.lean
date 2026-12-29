module

public import Verify.Harness
import Terminal.CoreCode.Mediation
import Terminal.CoreCode.Title
import Linger.Display.CoreCode.Title
import Linger.Session.CoreCode.Checkpoint
import Linger.Session.CoreCode.Record
public import Linger.Session.WorldCode.Client

public section

/-! Attached titles observed through a real client pty. The child is this
executable in raw mode, so only explicit probe inputs produce application output.
The receiver uses the public VT parser and its title/boundary projections.

`suites title <binary>` also drives a saved predecessor or an assembled CLI without
rebuilding it. The sampler cases instead exercise Client.attach linked into the
suite driver with a gated fixture sampler; changing the CLI argument cannot change
that implementation. `suites --title-probe` is the child dispatch, not a test suite. -/

namespace Linger.Display.Suites.Title

open Linger.Session.Shell
open Terminal
open Verify.Harness
open Os.Shell
open Linger.Display.Status (Status icon)
open Terminal.Title (maxChars)
open Terminal.Vt (Vt)

/-- Application bytes, deliberately independent of the title emitter under test. -/
private def editor : ByteArray := "\x1b]2;editor\x07".toUTF8

/-- At the full title budget, Unicode makes byte-based clipping observable too. -/
private def longEditor : String := String.ofList (List.replicate maxChars '😀')

/-- An unfinished hyperlink, OSC 8, longer than the mediator's cap, `oscCap`: the mediator holds it
whole until it ends (`Scan.oscHeld`), so that no client is shown it unfinished. -/
private def openOsc : ByteArray :=
  ("\x1b]8;;" ++ String.ofList (List.replicate (Terminal.Mediation.oscCap + 1) 'x')).toUTF8

/-- An unfinished DCS clients are shown as it streams: a sixel image's, `DCS q`. -/
private def openDcs : ByteArray := "\x1bPqtitle-probe".toUTF8

/-- A quiet window over which an attached client samples its title about three times. -/
def idleWindowMs : Nat := 3000

/-- Raw foreground program: lower-case keys open a partial sequence, their
upper-case partners finish it; `r` repeats an identical title, `l` writes a long one and `b` one
that holds U+202E, `p` answers a liveness probe with more lines than a screen holds, so that they
enter its history, and `q` exits. No shell prompt or startup file supplies output. -/
def probe : IO UInt32 := do
  let saved ← termRaw stdinFd
  try
    writeAll stdoutFd (editor ++ "\r\nTITLE-READY\r\n".toUTF8)
    let mut running := true
    while running do
      match ← read stdinFd 1 with
      | none =>
        running := false
      | some bytes =>
        for b in bytes.toList do
          match b.toNat with
          | 111 =>
            writeAll stdoutFd openOsc
          | 79 =>
            writeAll stdoutFd (ByteArray.mk #[0x07])
          | 100 =>
            writeAll stdoutFd openDcs
          | 68 =>
            writeAll stdoutFd "\x1b\\".toUTF8
          | 117 =>
            writeAll stdoutFd (ByteArray.mk #[0xE2])
          | 85 =>
            writeAll stdoutFd (ByteArray.mk #[0x82, 0xAC])
          | 114 =>
            writeAll stdoutFd editor
          | 108 =>
            writeAll stdoutFd ("\x1b]2;" ++ longEditor ++ "\x07").toUTF8
          | 98 =>
            writeAll stdoutFd "\x1b]2;a\u202Eb\x07".toUTF8
          | 112 =>
            writeAll stdoutFd (String.join (List.replicate 30 "\r\nTITLE-PONG")).toUTF8
          | 113 =>
            running := false
          | _ =>
            pure ()
    return 0
  finally
    termRestore stdinFd saved

/-- A fixture-owned counter file, zero until written. -/
private def counter (path : String) : IO Nat := do
  if ← System.FilePath.pathExists path then
    return (← IO.FS.readFile path).toNat?.getD 0
  return 0

/-- The title sampler the probe attaches with. Samples run one at a time: the first
waits for `release-failure` and fails, later ones wait for `release-valid` and report
one unread session. File gates keep each state observable without racing the
one-second interval; every finished sample, failed or not, is counted. -/
def fixtureSample (dir : String) (_ : Nat)
    (_ : Option (List (String × Linger.Display.Status.Attention))) (_ : List (String × Nat)) :
    IO Linger.Session.Shell.Client.Sample := do
  let serial := (← counter s!"{dir}/sample-count") + 1
  IO.FS.writeFile s!"{dir}/sample-count" (toString serial)
  try
    let gate := if serial == 1 then "release-failure" else "release-valid"
    unless ← waitFor hangMs (System.FilePath.pathExists s!"{dir}/{gate}") do
      throw (IO.userError "the fixture never released this title sample")
    if serial == 1 then
      throw (IO.userError "fixture title sample failure")
    return { summary := Linger.Display.Status.summary [.unread], statuses := [], known := [],
             alerts := [] }
  finally
    IO.FS.writeFile s!"{dir}/sample-finished" (toString serial)

/-- Exercise the public attach implementation linked into this executable, with
`fixtureSample` as its title sampler. Preserve the real attach outcome, and end as `main` does
where the attach left its sampler making a sample (`Client.sampling`): without that thread. -/
def attachProbe (name : String) : IO UInt32 := do
  let some dir ← IO.getEnv "LINGER_DIR" | return 2
  let again := Linger.Session.Shell.Client.reach name
  let .ok fd ← again | return 2
  let outcome ←
    Linger.Session.Shell.Client.beginningWith fd again fun view =>
        Linger.Session.Shell.Client.onKeyboard name fun line =>
          Linger.Session.Shell.Client.attach name { view, line } (fixtureSample dir)
  let code : UInt32 :=
    match outcome with
    | .ok .left | .ok .detached => 0
    | _ => 4
  if ← Linger.Session.Shell.Client.sampling then
    IO.Process.exit code.toUInt8
  return code

private structure Receiver where
  vt : Vt := Vt.init 80 24
  bytes : ByteArray := ByteArray.empty

private def receive (c : Client) (seen : IO.Ref Receiver) (ms : Nat := 100) : IO Unit := do
  let bytes ← drain c.fd ms
  seen.modify fun s => { vt := s.vt.feed bytes.toList, bytes := s.bytes ++ bytes }

private def awaitOutput (c : Client) (seen : IO.Ref Receiver) (p : Receiver → Bool)
    (what := "the attached client's output a check waits for") : IO Bool :=
  await what do
    receive c seen
    return p (← seen.get)

private def titleIs (title : String) (s : Receiver) : Bool :=
  s.vt.atBoundary && s.vt.windowTitle == title

private def since (s : Receiver) (start : Nat) : ByteArray := s.bytes.extract start s.bytes.size

private def startProbe (e : Env) (name : String) : IO Bool := do
  let self ← IO.appPath
  let (code, _, _) ← e.cli #["start", name, self.toString, "--title-probe"]
  let ready ←
    await s!"a capture of {name} to show TITLE-READY" do
        return has (← e.out #["capture", name]) "TITLE-READY"
  return code == 0 && ready

/-- What process `pid` uses from `/proc` while `window` runs: its own CPU milliseconds, and the CPU
milliseconds and minor faults of the children it reaped meanwhile, not of those it reaped before,
such as the `stty` runs that put an attached client's terminal in raw mode (`Os.Shell.termRaw`);
`none` where there is no `/proc`. -/
def usageDuring (pid : UInt32) (window : IO Unit) : IO (Option (Nat × Nat × Nat)) := do
  let start ← processUsage pid
  window
  let finish ← processUsage pid
  match start, finish with
  | some (before, reaped, faulted), some (after, children, faults) =>
    return some (after - before, children - reaped, faults - faulted)
  | _, _ =>
    return none

/-- The CPU milliseconds of process `pid` while `window` runs, its own and those of the children it
reaped meanwhile, as `usageDuring` measures them. -/
def cpuDuring (pid : UInt32) (window : IO Unit) : IO (Option (Nat × Nat)) := do
  return (← usageDuring pid window).map fun (own, children, _) => (own, children)

/-- An idle attached client, for `Linger.Session.Suites.Perf`: start a session running the
probe program, attach to it, and once the program's first output arrives measure the client's
CPU over `idleWindowMs` of quiet. Whether it attached, and that cost. -/
def idleRun (e : Env) : IO (Bool × Option (Nat × Nat)) := do
  let name := "title-idle"
  try
    let ready ← startProbe e name
    let c ← e.spawn #["attach", name] 80 24
    try
      let attached ← c.awaitNeedle "TITLE-READY"
      let cost ← cpuDuring c.pid (discard (drain c.fd idleWindowMs))
      return (ready && attached, cost)
    finally
      c.bye
  finally
    e.killAll #[name]

/-- One other session, either read or carrying unread output. Capture is used
only for an intentional acknowledgment; status and info must leave it unread. -/
private def attention (e : Env) (unread : Bool) : IO Bool := do
  let args := if unread then #["send", "title-other", "p"] else #["capture", "title-other"]
  let (code, _, _) ← e.cli args
  let settled ←
    await s!"title-other to read {if unread then "unread" else "seen"}" do
        return (← e.attention "title-other") == (if unread then .unread else .none)
  return code == 0 && settled

/-- This fixture has exactly one possible unread session; its glyph is shared
with the listing. Summary classification itself is covered by Linger.Display.Suites.Status. -/
private def expectedTitle (unread : Bool) : String :=
  let summary := Linger.Display.Status.summary (if unread then [.unread] else [])
  Linger.Display.Title.compose "title-main" "editor" summary maxChars

/-- At most the last 160 of `bytes`, as decimal codes, for a failure message. -/
private def codes (bytes : ByteArray) : String :=
  let shown := bytes.extract (bytes.size - 160) bytes.size
  s!"last {shown.size} of {bytes.size}: " ++
    " ".intercalate (shown.toList.map fun byte => toString byte.toNat)

private def splitCase (e : Env) (c : Client) (seen : IO.Ref Receiver)
    (label startKey endKey : String) (opening closing : ByteArray) (unread : Bool) : IO Unit := do
  let before ← seen.get
  let start := before.bytes.size
  let (openCode, _, _) ← e.cli #["send", "title-main", startKey]
  let opened ← awaitOutput c seen fun s => hasBytes (since s start) opening.toList
  let incomplete ← seen.get
  let changed ← attention e unread
  -- Allow a stale in-flight sample to complete, then a fresh sample after the
  -- one-second interval, including the response budget and client polling. A time claim, kept:
  -- the real client shows no event when it samples, so a host that delays the fresh sample past
  -- the window can only make the check miss a title written early, never fail a client that waits.
  receive c seen 2500
  let held ← seen.get
  let waited :=
    openCode == 0 && opened && !incomplete.vt.atBoundary && changed &&
      held.bytes.size == incomplete.bytes.size &&
      !held.vt.atBoundary &&
      held.vt.windowTitle == before.vt.windowTitle
  expect waited <|
      s!"{label}: attention refresh waits for the application boundary" ++
        if waited then ""
        else
          s!" (send status {openCode}, opened {opened}, attention changed {changed}, " ++
            s!"{incomplete.bytes.size} then {held.bytes.size} bytes, at a boundary " ++
            s!"{incomplete.vt.atBoundary} then {held.vt.atBoundary}, title " ++
            s!"{held.vt.windowTitle.quote} after {before.vt.windowTitle.quote}; bytes since " ++
            s!"the start, {codes (since held start)})"
  let (closeCode, _, _) ← e.cli #["send", "title-main", endKey]
  let completed ← awaitOutput c seen (titleIs (expectedTitle unread))
  let after ← seen.get
  let preserved :=
    closeCode == 0 && completed && hasBytes (since after start) (opening ++ closing).toList
  expect preserved <|
      s!"{label}: completion preserves bytes and emits the pending title" ++
        if preserved then ""
        else
          s!" (send status {closeCode}, pending title shown {completed}, title " ++
            s!"{after.vt.windowTitle.quote}; bytes since the start, {codes (since after start)})"

/-- A sequence the mediator holds until its end reaches no client unfinished: a partial UTF-8
character, held until its last byte, and an OSC longer than `oscCap`, held whole
(`Scan.oscHeld`). So the client stays at a boundary and its attention refresh goes ahead at once,
and the end shows the whole sequence together. `startKey` has the probe begin the sequence, whose
first bytes are `lead`, and `endKey` end it, all of it `whole`; `what` names it unfinished. -/
private def heldCase (e : Env) (c : Client) (seen : IO.Ref Receiver)
    (label what startKey endKey : String) (lead whole : List UInt8) (unread : Bool) : IO Unit := do
  let start := (← seen.get).bytes.size
  let (openCode, _, _) ← e.cli #["send", "title-main", startKey]
  let changed ← attention e unread
  let refreshed ← awaitOutput c seen (titleIs (expectedTitle unread))
  let held ← seen.get
  let alone := hasBytes (since held start) lead
  expect (openCode == 0 && changed && refreshed && held.vt.atBoundary && !alone) <|
      s!"{label}: {what} reaches no client, so the attention refresh goes ahead at once" ++
        s!" (send status {openCode}, attention changed {changed}, title shown {refreshed}, lead \
          shown {alone}; bytes since the start, {codes (since held start)})"
  let (closeCode, _, _) ← e.cli #["send", "title-main", endKey]
  let completed ← awaitOutput c seen fun s => hasBytes (since s start) whole
  let after ← seen.get
  expect (closeCode == 0 && completed && after.vt.atBoundary) <|
      s!"{label}: its end shows it whole" ++
        s!" (send status {closeCode}, shown {completed}; bytes since the start, \
          {codes (since after start)})"

/-- Ask the probe program for a pong and wait for it in the output that follows. -/
private def ping (c : Client) (seen : IO.Ref Receiver) : IO Bool := do
  let start := (← seen.get).bytes.size
  c.type "p"
  awaitOutput c seen fun s => hasText (since s start) "TITLE-PONG"

/-- A title sample is optional work on its own task, not part of the attachment.
The actual session CLI stays fixed; this executable supplies the linked Client
under test and the gated `fixtureSample`. -/
private def sampleCase (base : Env) : IO Unit := do
  let e := { base with dir := s!"{base.dir}/sampler" }
  makeClosed e.dir
  let name := "title-sampler"
  let self ← IO.appPath
  let attaching := { e with bin := self.toString }
  let titled (summary : String) :=
    titleIs (Linger.Display.Title.compose name "editor" summary maxChars)
  let count (file : String) := counter s!"{e.dir}/{file}"
  try
    let ready ← startProbe e name
    let c ← attaching.spawn #["--title-attach-probe", name]
    let seen ← IO.mkRef ({} : Receiver)
    try
      let initial ← awaitOutput c seen (titled "")
      let blocked ← await "one title sample to start" (return (← count "sample-count") == 1)
      let responsive ← ping c seen
      expect
          (ready && initial && blocked && responsive && (← count "sample-finished") == 0 &&
            (← e.info name "clients") == some "1")
          "a blocked title sample leaves the attachment responsive"
      IO.FS.writeFile s!"{e.dir}/release-failure" ""
      let unknown ← awaitOutput c seen (titled (String.singleton (icon .unknown)))
      let responsive ← ping c seen
      expect (unknown && responsive && (← e.info name "clients") == some "1")
          "a failed title sample shows unknown attention and the attachment stays responsive"
      IO.FS.writeFile s!"{e.dir}/release-valid" ""
      let recovered ← awaitOutput c seen (titled (Linger.Display.Status.summary [.unread]))
      let answered ← ping c seen
      expect (recovered && answered && (← e.info name "clients") == some "1")
          "a later title sample recovers the attention summary"
      -- Hold the next sample, one that starts once its gate is shut, then detach while it is
      -- outstanding: the gate stays shut, so the sample ends only by giving up, at the hang bound.
      IO.FS.removeFile s!"{e.dir}/release-valid"
      let before ← count "sample-count"
      let outstanding ←
        await "a title sample to start once its gate is shut" do
            return (← count "sample-count") > before
      let held ← count "sample-count"
      let detachStart := (← seen.get).bytes.size
      c.detach
      let cleared ← awaitOutput c seen (titleIs "")
      let released ←
        await s!"{name} to count 0 clients" (return (← e.info name "clients") == some "0")
      -- the client waits for no sample: its process ends while the one its sampler makes still
      -- waits for the gate, and without it
      let code ← c.awaitExit
      let unfinished : Bool := (← count "sample-finished") < held
      let handedBack := hasBytes (since (← seen.get) detachStart) (Terminal.Render.leaveAnsi 80)
      let before := (← e.info name "outseq").bind (·.toNat?)
      let (sendCode, _, _) ← e.cli #["send", name, "p"]
      let survived ←
        await s!"{name} to print TITLE-PONG after the send" do
            let after := (← e.info name "outseq").bind (·.toNat?)
            return before.isSome && after.getD 0 > before.getD 0 &&
                has (← e.out #["capture", name]) "TITLE-PONG"
      expect
          (outstanding && cleared && released && code == 0 && unfinished && handedBack &&
            sendCode == 0 &&
            survived)
          s!"detach releases the session at once and waits for no outstanding title sample \
            (status {code}, sample {held} unfinished as the client ended={unfinished})"
      IO.FS.writeBinFile s!"{e.dir}/attach.pty" (← seen.get).bytes
    finally
      c.bye (sendDetach := false)
  finally
    e.killAll #[name]

/-- A title is a view, which holds nobody's name and which nothing waits for. The end record of a
saved session is a FIFO nobody writes, as a disk that stalls, when a client attaches to another
session, so that the client's first sample waits in its open of it. Meanwhile a view of the saved
session and a kill of it, which read its record once the check has put it back, the read held up
for the sample alone, take its name; and the detach key ends the client, its sample waiting
still, where the host shows that it waits there (`waitsInOpen`). The CLI and its own sample are
under test. -/
private def stalledCase (base : Env) : IO Unit := do
  let e := { base with dir := s!"{base.dir}/stalled" }
  makeClosed e.dir
  let name := "title-stalled"
  let other := "title-ended"
  let record := s!"{e.dir}/{other}.end"
  let checkpoint := s!"{e.dir}/{other}.ckpt"
  let ending := ByteArray.mk (Linger.Session.Record.encode (.ended (.exited 3))).toArray
  let vt := (Vt.init 80 24).feedBytes "TITLE-ENDED".toUTF8
  try
    let ready ← startProbe e name
    IO.FS.writeBinFile checkpoint (Linger.Session.Checkpoint.saveBytes ⟨vt, e.dir, [], none⟩)
    IO.FS.writeBinFile record ending
    let ended := (← e.state other) == .exitedBad
    IO.FS.removeFile record
    let planted ← plantFifo record
    let c ← e.spawn #["attach", name] 80 24
    try
      let attached ← c.awaitNeedle "TITLE-READY"
      let reading ← awaitOpen c.pid
      let measured := (← waitsInOpen c.pid).isSome
      let aside ← setAside record
      IO.FS.writeBinFile record ending
      let viewer ← e.spawn #["attach", "--read-only", other] 80 24
      let (shown, viewed) ←
        try
          let shown ← viewer.awaitNeedle "TITLE-ENDED"
          viewer.detach
          pure (shown, ← viewer.awaitExit "the view of the saved session to end")
        finally
          viewer.bye (sendDetach := false)
      let (killed, _, _) ← e.cli #["kill", other]
      let dropped := !(← System.FilePath.pathExists checkpoint)
      let still := (← waitsInOpen c.pid) != some false
      expectMeasured measured
          (ready && ended && planted && attached && reading && aside && shown && viewed == 3 &&
            killed == 0 &&
            dropped &&
            still)
          s!"a title sample that waits on a disk keeps no attach and no kill from the session it \
            reads (in its open={reading} and after={still}, the view shown={shown}, its status \
            {viewed}, the kill's {killed}, the checkpoint dropped={dropped})"
      c.detach
      let code ← c.awaitExit "the client whose title sample waits on a disk to exit"
      expectMeasured measured (reading && still && code == 0)
          s!"the detach key ends an attach whose title sample waits on a disk (status {code})"
    finally
      discard <| (signalChild c.pid sigkill).toBaseIO
      c.bye (sendDetach := false)
  finally
    discard <| (IO.FS.removeFile s!"{record}.held").toBaseIO
    e.killAll #[name, other]

/-- The title suite, against `binary` when given and the built `linger` otherwise. -/
def run (binary : Option String := none) : IO UInt32 :=
  Env.suite "title" fun initial => do
    let e := { initial with bin := binary.getD initial.bin }
    try
      let ready ← startProbe e "title-main"
      let c ← e.spawn #["attach", "title-main"] 80 24
      let seen ← IO.mkRef ({} : Receiver)
      try
        let composed ← awaitOutput c seen (titleIs (expectedTitle false))
        expect (ready && composed && hasText (← seen.get).bytes "TITLE-READY")
            "attach composes the session name and the application's editor title"
        -- Sampling spawns no process, so the client reaps no child over the window, in which it
        -- samples about once a second, and the minor faults of the children it reaps there are 0
        -- at any load: a child that runs raises that count, where CPU comes in 10 ms ticks of which
        -- a short child is charged none. The `stty` runs that set its terminal end before the
        -- window. What its own CPU costs grows with the host's load, and
        -- `Linger.Session.Suites.Perf` reports it.
        let cost ← usageDuring c.pid (receive c seen idleWindowMs)
        expectMeasured cost.isSome (cost.all (·.2.2 == 0))
            s!"an idle attached client samples its title in its own process over {idleWindowMs} ms (own CPU ms, children's CPU ms and minor faults: {cost})"
        let otherReady ← startProbe e "title-other"
        let changed ← attention e true
        let before := ((← e.info "title-other" "behind").getD "").toNat?
        let refreshed ← awaitOutput c seen (titleIs (expectedTitle true))
        expect (otherReady && changed && refreshed)
            "unread output elsewhere refreshes the title while the application is silent"
        let (infoCode, _, _) ← e.cli #["ls", "--porcelain", "title-other"]
        let after := ((← e.info "title-other" "behind").getD "").toNat?
        expect
            (infoCode == 0 && before.isSome && before.getD 0 > 0 && after == before &&
              (← e.attention "title-other") == .unread)
            "info and asynchronous title sampling leave the unread count intact"
        heldCase e c seen "OSC" "an OSC longer than the mediator's cap" "o" "O"
            (openOsc.toList.take 4) (openOsc.toList ++ [0x07]) false
        splitCase e c seen "DCS" "d" "D" openDcs "\x1b\\".toUTF8 true
        heldCase e c seen "UTF-8" "a partial character" "u" "U" [0xE2] [0xE2, 0x82, 0xAC] false
        let unread ← attention e true
        let prefixed ← awaitOutput c seen (titleIs (expectedTitle true))
        let repeatStart := (← seen.get).bytes.size
        let (repeatCode, _, _) ← e.cli #["send", "title-main", "r"]
        let repeated ←
          awaitOutput c seen fun s =>
              titleIs (expectedTitle true) s && hasBytes (since s repeatStart) editor.toList &&
                hasBytes (since s repeatStart) (Terminal.Title.ansi (expectedTitle true))
        expect (unread && prefixed && repeatCode == 0 && repeated)
            "an identical application OSC title reasserts the shared context and attention suffix"
        let summary := Linger.Display.Status.summary [.unread]
        let (longCode, _, _) ← e.cli #["send", "title-main", "l"]
        let clipped ←
          awaitOutput c seen
              (titleIs (Linger.Display.Title.compose "title-main" longEditor summary maxChars))
        let displayed := (← seen.get).vt.windowTitle
        expect
            (longCode == 0 && clipped && displayed.length == maxChars &&
              displayed.endsWith (" · " ++ summary))
            "a long Unicode application title preserves attention within the shared title budget"
        -- an application title holding U+202E, which would reorder the text after it on a
        -- terminal that applies the bidirectional algorithm, is drawn with U+FFFD for it in the
        -- title linger writes after the program's own, which reaches the client as the program
        -- wrote it, as `editor` does
        let bidiStart := (← seen.get).bytes.size
        let bidiTitle := Linger.Display.Title.compose "title-main" "a\u202Eb" summary maxChars
        let (bidiCode, _, _) ← e.cli #["send", "title-main", "b"]
        let drawn ←
          awaitOutput c seen fun s =>
              titleIs bidiTitle s && hasBytes (since s bidiStart) (Terminal.Title.ansi bidiTitle)
        let bidiSeen ← seen.get
        expect
            (bidiCode == 0 && drawn && has bidiSeen.vt.windowTitle "title-main · a\uFFFDb" &&
              !bidiSeen.vt.windowTitle.any Linger.Target.Name.bidiControl)
            s!"an application title holding U+202E reaches the attached client's title with \
              U+FFFD for it ({escapedText bidiSeen.vt.windowTitle})"
        -- Detach with an unfinished DCS as well: handback must neutralize the
        -- receiver before clearing its title, without terminating the program.
        let detachStart := (← seen.get).bytes.size
        let (openCode, _, _) ← e.cli #["send", "title-main", "d"]
        let incomplete ←
          awaitOutput c seen fun s =>
              !s.vt.atBoundary && hasBytes (since s detachStart) openDcs.toList
        c.detach
        let cleared ← awaitOutput c seen (titleIs "")
        let exited ← c.awaitExit
        expect (openCode == 0 && incomplete && cleared && exited == 0)
            "detach clears the title at a complete boundary and exits promptly"
        let (finishCode, _, _) ← e.cli #["send", "title-main", "D"]
        let (pingCode, _, _) ← e.cli #["send", "title-main", "p"]
        let answered ←
          await "a capture of title-main to show TITLE-PONG" do
              return has (← e.out #["capture", "title-main"]) "TITLE-PONG"
        expect
            (finishCode == 0 && pingCode == 0 && answered &&
              (← e.info "title-main" "clients") == some "0")
            "the raw foreground program remains alive and answers after detach"
      finally
        c.bye (sendDetach := false)
    finally
      e.killAll #["title-main", "title-other"]
    sampleCase e
    stalledCase e

end Linger.Display.Suites.Title
