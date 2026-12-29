module

public import Verify.Harness
import Linger.App.CoreCode.Cli
import Linger.App.CoreCode.Client
import Linger.App.CoreCode.Wait
import Linger.App.WorldCode.Api
import Linger.Display.CoreCode.Alert
import Linger.Display.CoreCode.Status
import Linger.Os.CoreCode.Answer
import Linger.Session.WorldCode.Client
import Linger.Session.WorldCode.Daemon
import Linger.Session.WorldCode.Daemon.Loop
import Linger.Session.Suites.Delivery
import Linger.Session.Tests.Reads
public import Linger.Session.CoreCode.Machine -- shake: keep (the compiler unfolds `impl.State` publicly)
import Linger.Session.CoreCode.Checkpoint
import Linger.Session.CoreCode.Process
import Linger.Session.CoreCode.Wire
import Linger.Session.CoreSpec.Hold
import Linger.Target.CoreCode.Name
import Terminal.CoreSpec.Wrong
public import Linger.Session.CoreSpec
import Linger.Session.Suites.Worker

public section

/-! # Linger.Session.Suites.Attach — attach, detach, reattach, mirror, wait, hand-back, scrollback

The core session lifecycle plus the two things a client owes the user's terminal on
the way in and out.

The hand-back is compared against the emitter, not a copy of it: every expected
sequence is `Render.modeSet` / `csiNum` / `csiPlain` / `escSeq` / `escCharset` of
the same argument `leaveAnsi` passes, and the CAN and ST check also requires `leaveFrom`
**verbatim** (`startsWithBytes back leave`). The per-sequence loop is kept for failure
localisation: green sequence lines plus a red `verbatim` line means the right
sequences in the wrong order or spacing, which one whole-blob comparison could not
tell you.

WHAT COULD NOT BE DERIVED: the printf'd full-screen-app state in check 9 is the
*application's* bytes, not linger's, so `modeSet 1049 true` and `csiNum2 5 10 0x72`
are used only as spellers for two standard sequences — that is not a tie to an
emitter, and it should not be read as one. -/

namespace Linger.Session.Suites.Attach

open Terminal
open Verify.Harness
open Terminal.Render (leaveAnsi modeSet csiNum csiNum2 csiPlain csiPriv escSeq escCharset titleAnsi
  shapeAnsi)
open Terminal.Vt (Vt)
open Linger.Session (outputChunk)
open Linger.Session.Shell.Daemon (outbufCap)

/-- Drive the actual effect interpreter with real sockets and counted checkpoint
hooks. Keeping the roster in this process prevents a reconnect from reusing the
closed fd and accidentally hiding a phantom attached client. -/
def closeFeedback (e : Env) : IO Unit := do
  let path := s!"{e.dir}/close-feedback.sock"
  let listener ← Os.Shell.unixListen path
  try
    for exiting in [false, true] do
      let peer ← connectedOr "the close-feedback peer" (← Os.Shell.unixConnect path)
      let accepted ← Os.Shell.accept listener
      if accepted < 0 then
        throw (IO.userError "close-feedback socket was not accepted")
      let fd := accepted.toUInt64.toUInt32
      let saved ← IO.mkRef (0 : Nat)
      let dropped ← IO.mkRef (0 : Nat)
      let st :=
        (Linger.Session.Tests.Reads.run (.boot (Terminal.Vt.Vt.init 20 5) [] [])
            [.connected fd.toNat,
              .bytes fd.toNat (Linger.Session.Wire.encode (.attach .writable 20 5)),
              .ptyOut "pending checkpoint".toUTF8.toList]).1
      try
        let after ←
          Worker.withChannel fun channel => do
              let rt ← Worker.runtime channel st listener listener [{ fd }]
              let rt : Linger.Session.Shell.Daemon.Rt Linger.Session.impl :=
                { rt with
                  saveCkpt := fun _ _ => saved.modify (· + 1), dropCkpt := dropped.modify (· + 1) }
              if exiting then
                Worker.turn rt [.childExited (.exited 0), .tick Linger.Session.ckptIntervalMs]
              else
                let rt ← Delivery.deliver rt fd (Linger.Session.Wire.encode .detachAll)
                Worker.turn rt []
        -- saves run on their own thread; wait for them as the daemon does before exiting
        let after ← Linger.Session.Shell.Daemon.finishSaves after
        let clients := (Linger.Session.infoFields after.st).lookup "clients"
        if exiting then
          -- the attached client saw the end, which deletes the checkpoint once; the queued
          -- tick, which would save the pending change, is discarded with the rest of the queue
          expect (after.exiting && (← saved.get) == 0 && (← dropped.get) == 1)
              "child exit seen by an attached client deletes the checkpoint once and discards \
                queued events"
        else
          expect (clients == some "0" && after.conns.isEmpty && (← saved.get) == 1)
              "detach-all removes the size owner and checkpoints the last detach"
      finally
        Os.Shell.close peer
  finally
    Os.Shell.close listener
    IO.FS.removeFile path

/-- The hazards `leaveAnsi` undoes, each spelled with the emitter's own primitive
and the same argument `leaveAnsi` passes it — so this list cannot become a stale
copy of the emitter. Every group must appear in the epilogue.

From `Render.leaveAnsi`'s docstring, which is where the *reasons* live: a shell
that inserts instead of overwriting, addresses relative to a stale region, does
not wrap or scrolls inside six lines (`4l`, `?6l`, `?7h`, `CSI r`), or draws within the
margins a program left (`?69l`); a link on what it prints (`OSC 8 ; ; ST`); a program's
colours (`OSC 104`, `110`, `111`, `112`); tab stops a program moved (DECST8C); a cursor you
cannot see or that keeps the program's shape, pastes arriving wrapped in `ESC [ 200 ~`,
clicks or focus changes arriving as garbage on the command line (`?25h`, `CSI 0 SP q`,
`CSI 7 SP q`, `?2004l`, the mouse modes, `?1004l`); arrow and keypad keys sending application
forms the line editor does not bind (`?1l`, `ESC >`); keys with modifiers, or every key, arriving
encoded as xterm's modifyOtherKeys or kitty's keyboard protocol encodes them (`CSI > 4 m`,
`CSI < 99 u`); line-drawing ASCII (`( B`, `) B`, `SI`);
a coloured prompt (`SGR 0`); the session's window title (empty `OSC 2 BEL`). termios restores
none of it — that is the kernel's line discipline, not the terminal's state. -/
def leaveCases : List (List (List UInt8) × String) :=
  [([modeSet 1049 false], "leaves the alt screen"), ([csiNum 4 0x6C], "clears insert mode"),
    ([modeSet 69 false], "turns the left and right margins off"),
    ([Render.Write.unlink.bytes], "ends a hyperlink"),
    ([(Render.Write.colourReset 104).bytes, (Render.Write.colourReset 110).bytes,
        (Render.Write.colourReset 111).bytes, (Render.Write.colourReset 112).bytes],
      "gives the colours back to the terminal's own"),
    ([csiPriv 5 0x57], "sets a tab stop every eight columns"),
    ([modeSet 25 true], "shows the cursor"),
    ([shapeAnsi 0, shapeAnsi 7], "restores the terminal's own cursor shape"),
    ([modeSet 2004 false], "clears bracketed paste"),
    ([modeSet 1000 false, modeSet 1002 false, modeSet 1003 false, modeSet 1006 false],
      "clears mouse reporting"),
    ([modeSet 1004 false], "clears focus events"),
    ([modeSet 1 false, escSeq 0x3E], "restores normal cursor/keypad keys"),
    ([Terminal.Keys.reset.bytes, Terminal.Keys.pop.bytes], "quiets the keys"),
    ([modeSet 6 false], "clears origin mode"), ([modeSet 7 true], "restores autowrap"),
    ([csiPlain 0x72], "restores the full scroll region"),
    ([escCharset 0x28 0x42, escCharset 0x29 0x42, [0x0F]], "restores the ASCII charset"),
    ([csiNum 0 0x6D], "resets the pen"), ([titleAnsi (Vt.init 1 1)], "clears the window title")]

/-- An unfinished sixel image, `DCS q`, as the shell's `printf` writes it: clients are shown it as
it streams, so it reaches a client before its end, which never comes. Literal `\033` for `printf`
to interpret, into the bytes of `openSixel`. -/
def openSixelCmd : String := "\\033Pq#0;2;0;0;0#0~~~~~~~~"

/-- The bytes `openSixelCmd` has `printf` write. -/
def openSixel : String := "\x1bPq#0;2;0;0;0#0~~~~~~~~"

/-- A full-screen application's opening sequences, as the shell's `printf` writes
them: alt screen, mouse reporting (1000 + SGR 1006), cursor hidden, an editor's
insert-mode bar cursor (`CSI 6 SP q`, as leanvim writes it), bracketed
paste, autowrap off, a six-line scroll region, DEC line drawing, a bold red pen,
application cursor keys, application keypad, a nonempty title followed by an
unfinished image (`openSixelCmd`), which reaches the client before detach. Literal `\033` for
`printf` to interpret. -/
def appStateCmd : String :=
  "printf '\\033[?1049h\\033[?1000h\\033[?1006h\\033[?25l\\033[6 q\\033[?2004h" ++
    "\\033[?7l\\033[5;10r\\033(0\\033[1;31;4m\\033[?1h\\033=X" ++
    "\\033]2;hostile-detach\\007" ++
    openSixelCmd ++
    "'; exec sleep 600\r"

/-- A ring of per-cell truecolour rows — the shape whose bytes the scrollback
budget exists for: ~40 B per column instead of one. -/
def tcScript : String :=
  "i=1\n" ++ "while [ $i -le 60 ]; do\n" ++ "  j=1\n" ++ "  while [ $j -le 20 ]; do\n" ++
    "    printf \"\\033[38;2;%d;20;30m\\033[48;2;40;%d;60mX\" " ++
    "$((i % 200)) $((j * 11 % 200))\n" ++
    "    j=$((j+1))\n" ++
    "  done\n" ++
    "  printf \"\\033[0m tcline-%d\\n\" $i\n" ++
    "  i=$((i+1))\n" ++
    "done\n"

/-- A client's own history: lines it printed before an attach, scrolled off its screen of `cols`
by `rows`. -/
private def ownHistory (cols rows : UInt32) : Vt :=
  (Vt.init cols.toNat rows.toNat).feed
    (String.join (List.replicate (rows.toNat + 3) "own\r\n")).toUTF8.toList

/-- What VTE does at ED 2 (`Vt.vteKeeps`), done by linger's terminal: line feeds that scroll at
least every row of its screen into its history, from whichever row they start. -/
private def vtePush (u : Vt) : Vt := u.feed (List.replicate (2 * u.rowCount - 1) 0x0A)

/-- `wait`, `info`, `ls` and `capture` see an ended session's status, not its screen: the result
of `w5`, whose program ended while nobody was attached, stays listed until one attach shows its
last screen and how its program ended, and is discarded once that client leaves, its end record
still answering `wait`. -/
private def unseenChecks (e : Env) : IO Unit := do
  let _ ← e.cli #["capture", "w5"]
  expect ((← e.state "w5") == .exitedBad)
      "an ended session nobody saw stays listed after wait, info, ls and capture"
  let looker ← e.spawn #["attach", "w5"]
  let shown ← looker.awaitNeedle "exit 37"
  looker.detach
  let told ← drainStr looker.fd hangMs
  let lookerRc ← looker.awaitExit
  looker.bye (sendDetach := false)
  let (afterRc, _, _) ← e.cli #["wait", "w5"]
  expect
      (shown && has told "ended (status 37)" && (← e.field "w5" "status").isNone &&
        !(← System.FilePath.pathExists s!"{e.dir}/w5.ckpt") &&
        (← e.info "w5" "pid").isNone &&
        afterRc == 37)
      s!"the first attach to an ended session shows its last screen and how it ended, and \
        discards it once it leaves ({lookerRc}, {afterRc}, {told})"
  -- what its program left stays the name's final screen (`step_final_screen`)
  let (keptRc, kept, _) ← e.cli #["capture", "w5"]
  let (keptHistoryRc, keptHistory, _) ← e.cli #["capture", "--history", "w5"]
  expect (keptRc == 0 && has kept "exit 37" && keptHistoryRc == 0 && has keptHistory "exit 37")
      s!"a capture shows what an ended session's program left once the first attach has \
        discarded it (rc={keptRc}, {keptHistoryRc})"

/-- A live daemon that cuts every reply it owes, as a daemon cuts a client whose reply its cap
cannot hold, at `socketPath`: it answers `info` with its program's pid, and closes the connection
on any other request, writing to `countPath` how many it has cut. It serves one connection at a
time until the hang guard and holds no lock on the name, as a daemon that has gone holds none. -/
def cuttingDaemon (socketPath readyPath countPath : String) : IO UInt32 := do
  let lfd ← Os.Shell.unixListen socketPath
  Os.Shell.setNonblock lfd
  try
    IO.FS.writeFile readyPath "ready"
    let fields := "pid\t1\ncreated\tfixture\ncmd\tfixture\n"
    let mut cut := 0
    let deadline := (← Os.Shell.monotonicMs) + hangMs
    while (← Os.Shell.monotonicMs) < deadline do
      let some fd ← acceptWithin lfd 100 | continue
      try
        let mut dec : Linger.Session.Wire.Decoder := {}
        let mut serving := true
        while serving && (← Os.Shell.monotonicMs) < deadline do
          let revs ← Os.Shell.poll #[fd] #[Os.Shell.POLLIN] 100
          if revs[0]! &&& (Os.Shell.POLLIN ||| Os.Shell.POLLHUP ||| Os.Shell.POLLERR) == 0 then
            continue
          -- a client that is done closes the connection or resets it
          let received ←
            try
              Os.Shell.read fd 65536
            catch _ =>
              pure none
          let some bytes := received | break
          let (next, msgs) := dec.feed bytes.toList
          dec := next
          for m in msgs do
            match m with
            | .info =>
              try
                Linger.Session.Shell.Client.sendMsg fd (.infoReply fields.toUTF8.toList)
                Linger.Session.Shell.Client.sendMsg fd .done
              catch _ =>
                serving := false
            | _ =>
              cut := cut + 1
              IO.FS.writeFile countPath (toString cut)
              serving := false
      finally
        Os.Shell.close fd
    return 0
  finally
    Os.Shell.close lfd

/-- Run `linger args` while a daemon that cuts every reply it owes (`--cutting-daemon`) listens
for the session `name`: what the command returned, and how many requests the daemon cut. -/
private def cutRun (e : Env) (name : String) (args : Array String) :
    IO ((UInt32 × String × String) × Nat) := do
  let socketPath := s!"{e.dir}/{name}.sock"
  let readyPath := s!"{e.dir}/{name}.ready"
  let countPath := s!"{e.dir}/{name}.cut"
  let app := (← IO.appPath).toString
  let server ←
    launch
        (IO.Process.spawn
          { cmd := app, args := #["--cutting-daemon", socketPath, readyPath, countPath],
            stdout := .null, stderr := .null })
  try
    unless ← awaitListening server readyPath s!"the cutting daemon of {name}" do
      throw (IO.userError s!"cutting daemon {name} did not become ready")
    let ran ← e.cli args
    let counted ←
      try
        pure (← IO.FS.readFile countPath).toNat?
      catch _ =>
        pure none
    return (ran, counted.getD 0)
  finally
    reapOrKill server 0
    for path in [socketPath, readyPath, countPath] do
      try
        IO.FS.removeFile path
      catch _ =>
        pure ()

/-- End a new session `name` as a client attached to it sees: its shell prints what `echo`
computes, so the screen shows the result and the typed line does not, and exits with `status`.
Whether the client was attached and the session's holder has gone, which removes the session's
socket and lets its locks go after its worker ended, so the name is free. -/
private def endSeen (e : Env) (name echo : String) (status : Nat) : IO Bool := do
  let client ← e.spawn #["attach", name] 80 24
  let attached ← e.awaitClients name 1
  let holder ← e.holderPid name
  client.type s!"echo {echo}; exec sh -c 'exit {status}'\r"
  let _ ← client.awaitExit s!"the client of {name} to exit as its program ends"
  client.bye (sendDetach := false)
  let some pid := holder | return false
  let gone ← await s!"the holder of {name} to end" (hasEnded pid)
  return attached && gone

/-- The files of the session ID `id` in the suite's state directory, its `logs` and its `.locks`,
each below the state directory: every one whose name is the ID, a dot and more, as linger names
each file it keys by an ID. -/
private def filesOf (e : Env) (id : String) : IO (List String) := do
  let mut found := []
  for sub in ["", "/logs", "/.locks"] do
    let dir := System.FilePath.mk s!"{e.dir}{sub}"
    if ← dir.isDir then
      for entry in ← dir.readDir do
        if entry.fileName.startsWith s!"{id}." then
          found := found ++ [s!"{sub}/{entry.fileName}"]
  return found

/-- Wait for the last writes of the session `name`, whose holder was `holder`, to be over: its
daemon tells how the session ended before it makes them, and answers for it until they are. -/
private def settled (name : String) (holder : Option UInt32) : IO Unit := do
  if let some pid := holder then
    discard <| await s!"the holder of {name} to end" (hasEnded pid)

/-- A program's own end leaves its terminal as the name's final screen, seen or not
(`step_final_screen`): a capture shows it, screen and history, once the session has ended, until a
kill discards it or the next session under the name starts; a kill's ending leaves none. A
capture that races the program's end is answered as if it came after it: never that its
connection was lost, nor that another process holds the name. -/
private def finalChecks (e : Env) : IO Unit := do
  -- seen: a client is attached as the program ends, so the session itself is discarded
  let seen ← e.spawn #["attach", "fin"] 80 24
  let attached ← e.awaitClients "fin" 1
  let holder ← e.holderPid "fin"
  seen.type "echo fin-$((6*7)); exec sh -c 'exit 3'\r"
  let _ ← seen.awaitExit "the client of fin to exit as its program ends"
  seen.bye (sendDetach := false)
  let (screenRc, screen, _) ← e.cli #["capture", "fin"]
  let (historyRc, history, _) ← e.cli #["capture", "--history", "fin"]
  settled "fin" holder
  let discarded := !(← System.FilePath.pathExists s!"{e.dir}/fin.ckpt")
  expect
      (attached && discarded && screenRc == 0 && has screen "fin-42" && historyRc == 0 &&
        has history "fin-42")
      s!"a capture of a session whose program ended as it was seen shows its final screen and \
        history (rc={screenRc}, {historyRc})"
  -- the listing of every session no longer shows it, and `ls fin` lists how it ended: ended, as
  -- its program failed, with nothing unread, as no session is left to look at, never `(busy)`,
  -- and with no state, as it neither runs nor is saved (`named_as_listed`)
  let (seenRc, seenRow, _) ← e.cli #["ls", "fin"]
  let (_, seenInfo, _) ← e.cli #["ls", "--porcelain", "fin"]
  let seenRecord := (listingRecords seenInfo).find? (·.lookup "name" == some "fin")
  expect
      (seenRc == 0 && has seenRow "ended (status 3)" && !has seenRow "(busy)" &&
        seenRecord.map Linger.Display.Listing.statusOf == some ⟨.none, .exitedBad⟩ &&
        (seenRecord.bind (·.lookup "state")).isNone &&
        seenRecord.bind (·.lookup "exit") == some "3")
      s!"ls of a name whose session ended as it was seen lists how it ended, with nothing unread \
        (rc={seenRc}, {seenRow.trimAscii.toString}, {seenInfo.trimAscii.toString})"
  -- the next session under the name removes it as it starts, and a kill's ending leaves none
  let (startRc, _, _) ← e.cli #["start", "fin", "sleep", "600"]
  let (liveRc, live, _) ← e.cli #["capture", "fin"]
  let holder ← e.holderPid "fin"
  let (killRc, _, _) ← e.cli #["kill", "fin"]
  settled "fin" holder
  let (afterRc, _, afterErr) ← e.cli #["capture", "fin"]
  expect
      (startRc == 0 && liveRc == 0 && !has live "fin-42" && killRc == 0 && afterRc == 127 &&
        has afterErr "no session")
      s!"the next session under a name removes its final screen, and a kill's ending leaves \
        none (rc={startRc}, {liveRc}, {killRc}, {afterRc})"
  -- a kill of an ended session discards its final screen with its checkpoint
  e.typeIn "fin-kill" #["echo kept-$((6*7)); exec sh -c 'exit 5'"]
  let ended ←
    await "fin-kill to be listed as ended with status 5" do
        return (← e.state "fin-kill") == .exitedBad && (← e.field "fin-kill" "exit") == some "5"
  let (shownRc, shown, _) ← e.cli #["capture", "fin-kill"]
  -- its daemon writes the final screen once it has told how the session ended
  let left ← awaitPath s!"{e.dir}/fin-kill.final"
  let (discardRc, _, _) ← e.cli #["kill", "fin-kill"]
  discard <| e.letGo "fin-kill"
  let (goneRc, _, goneErr) ← e.cli #["capture", "fin-kill"]
  let gone := !(← System.FilePath.pathExists s!"{e.dir}/fin-kill.final")
  expect
      (ended && shownRc == 0 && has shown "kept-42" && left && discardRc == 0 && goneRc == 127 &&
        has goneErr "no session" &&
        gone)
      s!"kill discards an ended session's final screen, and capture then finds none \
        (rc={shownRc}, {discardRc}, {goneRc})"
  -- what the kill discarded had news nobody saw; `ls fin-kill` lists how it ended, with nothing
  -- unread, as no session is left to look at, and never `(busy)` (`named_as_listed`)
  let (discardedRc, discardedRow, _) ← e.cli #["ls", "fin-kill"]
  let (_, discardedInfo, _) ← e.cli #["ls", "--porcelain", "fin-kill"]
  let discardedRecord := (listingRecords discardedInfo).find? (·.lookup "name" == some "fin-kill")
  expect
      (discardedRc == 0 && has discardedRow "ended (status 5)" && !has discardedRow "(busy)" &&
        discardedRecord.map Linger.Display.Listing.statusOf == some ⟨.none, .exitedBad⟩ &&
        (discardedRecord.bind (·.lookup "state")).isNone &&
        discardedRecord.bind (·.lookup "exit") == some "5")
      s!"ls of an ended session a kill discarded lists how it ended, with nothing unread \
        (rc={discardedRc}, {discardedRow.trimAscii.toString}, \
        {discardedInfo.trimAscii.toString})"
  -- a capture as the program ends: whatever it meets, the daemon answering, ending or gone, it
  -- shows the screen, which the ending leaves as it was
  let mut answered := true
  let mut said := ""
  for i in [0:6] do
    let name := s!"fin-race-{i}"
    e.typeIn name #[s!"echo race-$((40+{i})); read line; exit 0"]
    let marker := s!"race-{40 + i}"
    let shownLive ← e.awaitCapture name marker
    e.typeIn name #[""]
    let (raceRc, raced, raceErr) ← e.cli #["capture", name]
    unless shownLive && raceRc == 0 && has raced marker do
      answered := false
      said := said ++ s!" {name}: rc={raceRc} {raceErr.trimAscii}"
    let _ ← await s!"{name} to be listed as ended" (return (← e.state name) == .exitedOk)
    let _ ← e.cli #["kill", name]
  expect answered s!"a capture as the program ends shows its screen:{said}"
  -- one round: the program prints and ends while its daemon is stopped, so the round after the
  -- daemon continues reads its last output and its end together, and the final screen is the
  -- state that round leaves, the last output's. A client is attached, so the ending is seen and
  -- leaves no checkpoint, and the capture reads the final screen.
  let fifo := s!"{e.dir}/fin-batch.fifo"
  let made ← IO.Process.output { cmd := "mkfifo", args := #[fifo] }
  let (batchRc, _, _) ←
    e.cli
        #["start", "fin-batch", "sh", "-c",
          s!"read go < '{fifo}'; printf 'batch-%s' $((6*7)); exit 6"]
  let batch ← e.spawn #["attach", "fin-batch"] 80 24
  let watched ← e.awaitClients "fin-batch" 1
  let holder ← e.holderPid "fin-batch"
  let program := ((← e.field "fin-batch" "pid").bind String.toNat?).map UInt32.ofNat
  let daemon ← e.daemon "fin-batch"
  let mut ordered := false
  if let (some pid, some held) := (program, daemon) then
    let paused ←
      if ← held.signal Os.Shell.sigstop then
        await "the daemon of fin-batch to stop" (stopped held.pid)
      else
        pure false
    -- the program opens the fifo to read it, so this write ends once the program has read it
    let _ ← IO.asTask (prio := .dedicated) (IO.FS.writeFile fifo "go\n")
    let ended ← await "the program of fin-batch to end while its daemon is stopped" (hasEnded pid)
    discard <| held.signal Os.Shell.sigcont
    ordered := paused && ended
  if let some held := daemon then
    held.close
  let _ ← batch.awaitExit "the client of fin-batch to exit as its program ends"
  batch.bye (sendDetach := false)
  -- its client hears the ending before the daemon discards what it saved
  let unsaved ←
    await "the checkpoint of fin-batch to go"
        (return !(← System.FilePath.pathExists s!"{e.dir}/fin-batch.ckpt"))
  let (lastRc, last, _) ← e.cli #["capture", "fin-batch"]
  settled "fin-batch" holder
  expect
      (made.exitCode == 0 && batchRc == 0 && watched && ordered && unsaved && lastRc == 0 &&
        has last "batch-42")
      s!"the final screen holds the output the daemon read in the round of the program's end \
        (rc={batchRc}, {lastRc}; stopped and ended: {ordered})"
  let _ ← e.cli #["kill", "fin-batch"]
  -- a kill that a daemon takes as its program ends by itself: the daemon closes the connection
  -- and goes, holding no lock, and the final screen its program left is there, which the kill
  -- discards once the name is free, as it does with no daemon
  let krSeen ← endSeen e "fin-kr" "kr-$((6*7))" 0
  let krLeft ← System.FilePath.pathExists s!"{e.dir}/fin-kr.final"
  let ((krRc, _, _), krCut) ← cutRun e "fin-kr" #["kill", "fin-kr"]
  let (krAfterRc, _, krAfterErr) ← e.cli #["capture", "fin-kr"]
  expect
      (krSeen && krLeft && krRc == 0 && krCut == 1 && krAfterRc == 127 &&
        has krAfterErr "no session")
      s!"a kill a daemon takes as its program ends by itself discards the final screen the \
        program left (rc={krRc}, {krAfterRc}; cut {krCut})"
  -- a live daemon that cuts every capture, as its cap cuts a reply it cannot hold, and still
  -- answers `info` is asked once more, and its second cut is its answer
  let ((cutRc, _, cutErr), cutCount) ← cutRun e "fin-cut" #["capture", "fin-cut"]
  expect (cutRc == 1 && has cutErr "connection lost for 'fin-cut'" && cutCount == 2)
      s!"a capture a live daemon cuts twice says the connection was lost (rc={cutRc}, cut \
        {cutCount}: {cutErr.trimAscii})"
  -- a rename onto the name of a session whose ending was seen takes it as a start does, and
  -- replaces that session: every file of it goes, its final screen, end record, log and lock
  -- files, so once the renamed session moves on, the name has no session to capture or wait for
  let rnSeen ← endSeen e "fin-rn" "rn-$((6*7))" 0
  let rnLeft ← filesOf e "fin-rn"
  let (rnStartRc, _, _) ← e.cli #["start", "fin-rn-b", "sleep", "600"]
  let (rnInRc, _, _) ← e.cli #["rename", "fin-rn-b", "fin-rn"]
  let rnKept ← filesOf e "fin-rn"
  let (rnOutRc, _, _) ← e.cli #["rename", "fin-rn", "fin-rn-c"]
  let (rnRc, _, rnErr) ← e.cli #["capture", "fin-rn"]
  let (rnWaitRc, _, _) ← e.cli #["wait", "fin-rn"]
  expect
      (rnSeen && rnLeft.contains "/fin-rn.end" && rnStartRc == 0 && rnInRc == 0 && rnKept.isEmpty &&
        rnOutRc == 0 &&
        rnRc == 127 &&
        has rnErr "no session" &&
        rnWaitRc == 127)
      s!"a rename onto the name of a session whose ending was seen removes every file of it \
        (rc={rnStartRc}, {rnInRc}, {rnOutRc}, {rnRc}, {rnWaitRc}; left {rnLeft}, kept {rnKept})"
  let _ ← e.cli #["kill", "fin-rn-c"]
  -- so does one onto the name of an ended session with a fresh ID, as a session started under
  -- the name of a renamed one has
  let (faRc, _, _) ← e.cli #["start", "fin-fa", "sleep", "600"]
  let (faAwayRc, _, _) ← e.cli #["rename", "fin-fa", "fin-fa-r"]
  let faSeen ← endSeen e "fin-fa" "fa-$((6*7))" 0
  let faId ←
    try
      IO.FS.readFile s!"{e.dir}/names/fin-fa"
    catch _ =>
      pure ""
  let faLeft ←
    if faId.startsWith "." then
      filesOf e faId
    else
      pure []
  let (faBackRc, _, _) ← e.cli #["rename", "fin-fa-r", "fin-fa"]
  let faKept ←
    if faId.startsWith "." then
      filesOf e faId
    else
      pure []
  expect
      (faRc == 0 && faAwayRc == 0 && faSeen && faLeft.contains s!"/{faId}.end" && faBackRc == 0 &&
        faKept.isEmpty)
      s!"a rename onto the name of an ended session with a fresh ID removes every file of it \
        (rc={faRc}, {faAwayRc}, {faBackRc}; {faId}: left {faLeft}, kept {faKept})"
  let _ ← e.cli #["kill", "fin-fa"]
  -- and one onto the name of an ended session that a rename gave it, its ID a key: once the name
  -- leads elsewhere, the key would lead to that session again, so none of its files stays, and
  -- the key has no session to wait for
  let (kaRc, _, _) ← e.cli #["start", "fin-ka", "/bin/sh"]
  let (kaAwayRc, _, _) ← e.cli #["rename", "fin-ka", "fin-kp"]
  let kaSeen ← endSeen e "fin-kp" "ka-$((6*7))" 0
  let kaLeft ← filesOf e "fin-ka"
  let (koRc, _, _) ← e.cli #["start", "fin-ko", "sleep", "600"]
  let (kaOverRc, _, _) ← e.cli #["rename", "fin-ko", "fin-kp"]
  let kaKept ← filesOf e "fin-ka"
  let (kaWaitRc, _, _) ← e.cli #["wait", "fin-ka"]
  expect
      (kaRc == 0 && kaAwayRc == 0 && kaSeen && kaLeft.contains "/fin-ka.end" && koRc == 0 &&
        kaOverRc == 0 &&
        kaKept.isEmpty &&
        kaWaitRc == 127)
      s!"a rename onto the name a rename gave an ended session removes every file of it, so its \
        key leads nowhere (rc={kaRc}, {kaAwayRc}, {koRc}, {kaOverRc}, {kaWaitRc}; left {kaLeft}, \
        kept {kaKept})"
  let _ ← e.cli #["kill", "fin-kp"]
  -- a start over a final screen it cannot read starts, and removes it: only putting it back
  -- after a failed start needs its bytes
  let urSeen ← endSeen e "fin-ur" "ur-$((6*7))" 0
  let urFinal := s!"{e.dir}/fin-ur.final"
  let urLocked ← IO.Process.output { cmd := "chmod", args := #["000", urFinal] }
  let (urRc, _, urErr) ← e.cli #["start", "fin-ur", "sleep", "600"]
  let (urShownRc, urShown, _) ← e.cli #["capture", "fin-ur"]
  let urGone := !(← System.FilePath.pathExists urFinal)
  expect
      (urSeen && urLocked.exitCode == 0 && urRc == 0 && urShownRc == 0 && !has urShown "ur-42" &&
        urGone)
      s!"a start over a final screen it cannot read starts and removes it (rc={urRc}, \
        {urShownRc}: {urErr.trimAscii})"
  let _ ← e.cli #["kill", "fin-ur"]
  -- a start whose program cannot start, over a final screen it cannot put back, answers as the
  -- program's failure does
  let pbSeen ← endSeen e "fin-pb" "pb-$((6*7))" 0
  let pbBlock := s!"{e.dir}/fin-pb.final.tmp"
  IO.FS.createDirAll pbBlock
  let (pbRc, _, pbErr) ← e.cli #["start", "fin-pb", "linger-no-such-program-42"]
  IO.FS.removeDirAll pbBlock
  expect (pbSeen && pbRc == 127 && has pbErr "not found")
      s!"a program that cannot start answers 127 though the final screen cannot be put back \
        (rc={pbRc}: {pbErr.trimAscii})"

/-- A `find` result in a failure label: `-1` for absent. -/
private def idxStr (o : Option Nat) : String := (o.map toString).getD "-1"

/-- What a program sets on its terminal, the session's terminal keeps: an editor's insert-mode
bar cursor, as leanvim writes it (`CSI 6 SP q`, the application's bytes, spelled as such),
reaches the client live, and a reattach's repaint sets it again. -/
private def shapeChecks (e : Env) (cols rows : UInt32) : IO Unit := do
  let bar : List UInt8 := [0x1B, 0x5B, 0x36, 0x20, 0x71]
  let s1 ← e.spawn #["attach", "shape"] cols rows
  let _ ← e.awaitClients "shape" 1
  s1.type "printf '\\033[6 q'; echo bar-$((40+2))\r"
  let live ← IO.mkRef ByteArray.empty
  let barred ← s1.awaitText live (hasText · "bar-42")
  s1.detach
  let _ ← s1.awaitText live (hasBytes · (Terminal.Render.leaveAnsi cols.toNat))
  let _ ← s1.awaitExit "the detached client of shape to exit"
  s1.bye (sendDetach := false)
  let s2 ← e.spawn #["attach", "shape"] cols rows
  let burst ← IO.mkRef ByteArray.empty
  let shaped ← s2.awaitText burst (hasBytes · bar)
  expect (barred && hasBytes (← live.get) bar && shaped)
      "reattach: a program's bar cursor comes back with the repaint"
  s2.bye
  e.killAll #["shape"]

/-- The pid a shell wrote to `path`, once it has. -/
private def pidAt (path : String) : IO (Option UInt32) := do
  unless ← await s!"{path}.done to exist" (System.FilePath.pathExists s!"{path}.done") do
    return none
  return ((← IO.FS.readFile path).trimAscii.toString.toNat?).map UInt32.ofNat

/-- The directory of the group checks' scripts, of the pids their jobs record and of what each job
hears, made if need be. -/
private def groupDir (e : Env) : IO String := do
  let dir := s!"{e.dir}/group"
  IO.FS.createDirAll dir
  return dir

/-- The shell line that records, in `dir`, the pid of the job just started as `job`, then says it
has (`pidAt`). -/
private def recordJob (dir job : String) : String := s!"echo $! > {dir}/{job}; : > {dir}/{job}.done"

/-- The shell line that starts the background job `job` of the session `name`: it notes, a line each,
the hang-ups it hears (`hangUps`) and runs on until `dir` holds `name.over`, which ends every job of
the session, so that no check signals one. It says that it hears them by recording its pid
(`recordJob`, `pidAt`) once its trap is set. -/
private def listener (dir name job : String) : String :=
  s!"(trap 'echo hup >> {dir}/{job}.heard' HUP; : > {dir}/{job}.set; \
    {untilExists dir s!"{dir}/{name}.over"}) & job=$!\n\
    {untilExists dir s!"{dir}/{job}.set"}\n\
    echo $job > {dir}/{job}; : > {dir}/{job}.done"

/-- How many hang-ups the job `job` heard (`listener`). -/
private def hangUps (dir job : String) : IO Nat := do
  return (lines (← readText s!"{dir}/{job}.heard")).length

/-- Whether the job whose pid a shell recorded still runs. -/
private def runs : Option UInt32 → IO Bool
  | none => return false
  | some pid => return !(← hasEnded pid)

/-- The process group of the job whose pid a shell recorded (`pidAt`): empty for none, or for a job
that has ended. -/
private def groupOf : Option UInt32 → IO String
  | none => return ""
  | some pid => return ((← procOf pid).map (toString ·.group)).getD ""

/-- A kill asks its session's program to end and waits for it, whatever time that takes
(`stops_exactly`, `kill_waits_for_program`). The program, which saves its work once its terminal
hangs up, saves for eleven seconds, and:

* it hears one hang-up in all that time, as a job of its process group does, and a job in a process
  group of its own, as each background job of an interactive shell is, hears none and outlives the
  session;
* its daemon answers and shows what it writes meanwhile;
* the kill says that it waits, and answers 0 only once the program has ended by itself, its work
  saved, as its session's record then says.

Every process here ends by itself once told to, so a failed check leaves nothing behind. -/
private def savingKillChecks (e : Env) : IO Unit := do
  let dir ← groupDir e
  let name := "saving-kill"
  let saves := 11
  let file (what : String) := s!"{dir}/{name}.{what}"
  IO.FS.writeFile (file "sh")
      (s!"{listener dir name "beside"}\nset -m\n{listener dir name "apart"}\nset +m\n" ++
        s!"trap 'echo hup >> {dir}/program.heard; saving=1' HUP\n: > {file "set"}\n" ++
        "while [ -z \"$saving\" ]; do sleep 0.05; done\necho saving-$((40+2))\n" ++
        s!"sleep {saves}\n{untilExists dir (file "go")}\n" ++
        s!"echo work > {file "work"}\nexit 5\n")
  let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", file "sh"]
  try
    let ready ← awaitPath (file "set")
    let jobs ← ["beside", "apart"].mapM fun job => pidAt s!"{dir}/{job}"
    let groups ← jobs.mapM groupOf
    let began ← Os.Shell.monotonicMs
    let kill ← e.beside #["kill", name]
    let shown ← e.awaitCapture name "saving-42"
    let told ← kill.says (killWaits name)
    let waiting := !(← kill.ended)
    let running := (← e.info name "pid").isSome
    -- before the program ends, whose end hangs its group up once more
    let beside ←
      await "a job of the program's group to hear it hang up" do
          return (← hangUps dir "beside") == 1
    IO.FS.writeFile (file "go") ""
    let (killRc, _) ← kill.finish s!"the kill of {name} to end"
    let lasted := (← Os.Shell.monotonicMs) - began
    let heard ← ["program", "apart"].mapM (hangUps dir)
    let work := (← readText (file "work")).trimAscii.toString
    let record := (← e.reading name #["ls", "--porcelain", name]).out
    let outlives ← runs (jobs[1]?.join)
    expect (startRc == 0 && ready && shown && told)
        s!"a session that is asked to end answers and shows what its program writes as it saves, \
          and the kill says that it waits (shown {shown}, told {told})"
    expect
        (waiting && running && killRc == some 0 && lasted ≥ saves * 1000 && work == "work" &&
          has record "\"exit\":5")
        s!"a kill waits for a program that saves its work for longer than ten seconds, and the \
          program ends by itself, its work saved (waiting {waiting}, running {running}, exit \
          {killRc} after {lasted} ms, work {work.quote}, {record.trimAscii})"
    expect
        (jobs.all (·.isSome) && groups[0]? != groups[1]? && beside && heard == [1, 0] && outlives)
        s!"a kill hangs up its program's process group, once, and no job in a group of its own, \
          which outlives the session (groups {groups}, a job of the group {beside}, the program \
          and the job apart {heard}, outlives {outlives})"
  finally
    IO.FS.writeFile (file "go") ""
    IO.FS.writeFile (file "over") ""

/-- A program's own end is told at once, and linger signals nothing it leaves behind
(`stops_exactly`), as when a terminal closes: `wait` answers the program's status while a job of its
process group that ignores a hang-up, as `nohup` starts one, and a job in a process group of its
own, as each background job of an interactive shell is, run on. The kernel hangs the terminal up as
the program ends, which the first ignores and the second, not in the terminal's foreground, does not
hear. Both end by themselves once told to, so a failed check leaves nothing behind. -/
private def groupExitChecks (e : Env) : IO Unit := do
  let dir ← groupDir e
  let name := "own-exit"
  let file (what : String) := s!"{dir}/{name}.{what}"
  let kept := s!"{untilExists dir (file "over")}; echo finished >> {file "kept"}"
  -- the program exits once `go` exists, so that each job's group is read while both run
  IO.FS.writeFile (file "sh")
      (s!"nohup sh -c '{kept}' > /dev/null 2>&1 & {recordJob dir "kept"}\n" ++
        s!"set -m\n{listener dir name "left"}\nset +m\n" ++
        s!"{untilExists dir (file "go")}\nexit 37\n")
  let (_, _, _) ← e.cli #["start", name, "/bin/sh", file "sh"]
  try
    let jobs ← ["kept", "left"].mapM fun job => pidAt s!"{dir}/{job}"
    let groups ← jobs.mapM groupOf
    IO.FS.writeFile (file "go") ""
    let (exitRc, _, _) ← e.cli #["wait", name]
    let outlive ← jobs.mapM runs
    let heard ← hangUps dir "left"
    IO.FS.writeFile (file "over") ""
    let finished ← awaitPath (file "kept")
    expect
        (exitRc == 37 && jobs.all (·.isSome) && groups[0]? != groups[1]? && outlive.all id &&
          heard == 0 &&
          finished)
        s!"a job started with nohup and a job in a process group of its own run on, unsignalled, \
          once their session's program ends, and the first finishes its work (rc={exitRc}, groups \
          {groups}, run on {outlive}, heard {heard}, finished {finished})"
  finally
    IO.FS.writeFile (file "go") ""
    IO.FS.writeFile (file "over") ""

/-- A wait the daemon read before a program ended by itself hears how it ended at once
(`stops_exactly`): while a job of its process group that ignores a hang-up still runs, which ends
only once told to, so a failed check leaves nothing behind. -/
private def groupWaitChecks (e : Env) : IO Unit := do
  let dir ← groupDir e
  let name := "own-wait"
  let file (what : String) := s!"{dir}/{name}.{what}"
  -- a wait that the daemon has read before the program ends by itself: the daemon reads it no
  -- later than an info sent after it, which it answers before the program, waiting for `go`, can
  -- end
  IO.FS.writeFile (file "sh")
      (s!"(trap '' HUP; {untilExists dir (file "over")}) & {recordJob dir "own"}\n" ++
        s!"{untilExists dir (file "go")}\nexit 41\n")
  let (ownStartRc, _, _) ← e.cli #["start", name, "/bin/sh", file "sh"]
  let own ← pidAt s!"{dir}/own"
  let socket := s!"{e.dir}/{name}.sock"
  let waiterRaw ← Os.Shell.unixConnect socket
  let registered ←
    match waiterRaw with
    | .error _ =>
      pure false
    | .ok waiter =>
      do
        Linger.Session.Shell.Client.sendMsg waiter .wait
        match ← Os.Shell.unixConnect socket with
        | .error _ =>
          pure false
        | .ok control =>
          try
            let waiting ←
              Linger.Session.Shell.Client.Waiting.quietly (some ((← Os.Shell.monotonicMs) + hangMs))
            let answered ←
              Linger.Session.Shell.Client.oneShotOn control .info (fun _ => pure ()) waiting
            pure (answered matches .done)
          finally
            Os.Shell.close control
  IO.FS.writeFile (file "go") ""
  -- the first message the wait hears of how the session ended, and whether the job still ran when
  -- it did
  let told ← IO.mkRef (none : Option (Linger.Session.Wire.Msg × Bool))
  let decoder ← IO.mkRef ({} : Linger.Session.Wire.Decoder)
  let heard ←
    match waiterRaw with
    | .error _ =>
      pure false
    | .ok waiter =>
      await s!"the wait of {name} to hear how it ended" do
          let revs ← Os.Shell.poll #[waiter] #[Os.Shell.POLLIN] 100
          if revs[0]! &&& (Os.Shell.POLLIN ||| Os.Shell.POLLHUP ||| Os.Shell.POLLERR) == 0 then
            return false
          let some bytes ← Os.Shell.read waiter 65536 | return true
          if bytes.isEmpty then
            return true
          let (dec, msgs) := (← decoder.get).feed bytes.toList
          decoder.set dec
          let ending :=
            msgs.find? fun m =>
              match m with
              | .ended _ | .saved _ => true
              | _ => false
          if let some m := ending then
            told.set (some (m, ← runs own))
            return true
          return false
  if let .ok waiter := waiterRaw then
    Os.Shell.close waiter
  IO.FS.writeFile (file "over") ""
  let heardFirst ← told.get
  expect (ownStartRc == 0 && registered && heard && heardFirst == some (.ended (.exited 41), true))
      s!"a wait the daemon read before a program's own end hears how it ended while a job of its \
        group still runs (registered {registered}, heard {reprStr heardFirst})"

/-- Focus reports reach the program. One that enabled focus reporting reads nothing from a
watcher, then `Session.focusReport true` when a client that can type attaches and
`Session.focusReport false` when it detaches; one that did not enable it reads none. Each
program copies every byte it reads to a file, and a marker sent after each step orders what
must already be there. -/
def focusChecks (e : Env) : IO Unit := do
  let inputOf := fun (name : String) => s!"{e.dir}/{name}.input"
  let read : String → IO (List UInt8) := fun name => do
    return ((← (IO.FS.readBinFile (inputOf name)).toBaseIO).toOption.map (·.toList)).getD []
  -- pass every byte through at once, maybe enable focus reporting, say so, then copy input
  let script :=
    "stty -icanon -echo min 1; printf \"$1\"; printf ready; exec dd bs=1 of=\"$2\" 2>/dev/null"
  let startProbe : String → String → IO Unit := fun name enable => do
    let _ ← e.cli #["start", name, "/bin/sh", "-c", script, "sh", enable, inputOf name]
  let readyIn : String → IO Bool := fun name => e.awaitCapture name "ready"
  let attachAndLeave : Array String → String → IO Bool := fun args name => do
    let client ← e.spawn args 80 24
    let joined ← e.awaitClients name 1
    client.bye
    let left ← e.awaitClients name 0
    return joined && left
  -- what the program has read once it has read as many bytes as `expected` holds: a wrong byte
  -- reads apart from one that never came
  let arrived : String → List UInt8 → IO Bool := fun name expected => do
    let came ←
      await s!"the program of {name} to read {expected.length} bytes"
          (return (← read name).length ≥ expected.length)
    return came && (← read name) == expected
  let mark := "W".toUTF8.toList
  -- `send` delivers the marker after everything the step before it wrote to the program
  let marked : String → List UInt8 → IO Bool := fun name expected => do
    let _ ← e.cli #["send", name, "W"]
    arrived name expected
  startProbe "focus" "\\033[?1004h"
  startProbe "nofocus" ""
  let ready := (← readyIn "focus") && (← readyIn "nofocus")
  let watched ← attachAndLeave #["attach", "--read-only", "focus"] "focus"
  expect (ready && watched && (← marked "focus" mark))
      s!"a program that enabled focus reporting reads nothing from a watcher ({← read "focus"})"
  let typist ← e.spawn #["attach", "focus"] 80 24
  let focusedIn ← arrived "focus" (mark ++ Linger.Session.focusReport true)
  typist.bye
  let focusedOut ←
    arrived "focus" (mark ++ Linger.Session.focusReport true ++ Linger.Session.focusReport false)
  expect (focusedIn && focusedOut)
      s!"a program that enabled focus reporting reads focus in on attach and out on detach \
        ({← read "focus"})"
  let plain ← attachAndLeave #["attach", "nofocus"] "nofocus"
  expect (plain && (← marked "nofocus" mark))
      s!"a program that did not enable focus reporting reads no focus report ({← read "nofocus"})"
  e.killAll #["focus", "nofocus"]

/-- A terminal with no size yet, as `ssh -tt`, `docker exec -t` and a new `pty.openpty` give
before their first resize, attaches writable: the program reads what it types, the session takes
its size once it has one, and a terminal whose size drops back to 0×0 types on and leaves the
session's size alone. Each check reads the expansion, not the typed text, which the terminal
echoes whether or not the shell ran it. -/
def unsizedChecks (e : Env) : IO Unit := do
  let name := "unsized"
  let (startRc, _, _) ← e.cli #["start", name, "/bin/sh"]
  let ran (marker : String) : IO Bool := e.awaitCapture name marker
  let size : IO (Option String × Option String) := do
    return (← e.info name "cols", ← e.info name "rows")
  let typist ← e.spawn #["attach", name] 0 0
  try
    let joined ← e.awaitClients name 1
    typist.type "echo unsized-$((21+21))\r"
    -- its own terminal shows the answer too, and reading it keeps the client's output flowing
    let shown ← typist.awaitText (← IO.mkRef ByteArray.empty) (hasText · "unsized-42")
    expect (startRc == 0 && joined && shown && (← ran "unsized-42"))
        "a writable attach from a terminal with no size yet types into the session"
    typist.resize 100 30
    expect (← await s!"{name} to take 100x30" (return (← size) == (some "100", some "30")))
        "a terminal that attached with no size sizes the session once it has one"
    let sized ← e.spawn #["attach", name] 90 25
    try
      let resized ← await s!"{name} to take 90x25" (return (← size) == (some "90", some "25"))
      sized.resize 0 0
      -- Each round the client reads its size before its input and its daemon's output, so once
      -- its terminal shows the answer to a line typed after the resize, it has sent the 0×0, and
      -- the next line follows it on the same connection.
      sized.type "echo first-$((1+1))\r"
      let answered ← sized.awaitText (← IO.mkRef ByteArray.empty) (hasText · "first-2")
      sized.type "echo zero-$((20+22))\r"
      expect (resized && answered && (← ran "zero-42") && (← size) == (some "90", some "25"))
          "a terminal whose size drops to 0x0 types on and leaves the session's size alone"
    finally
      sized.bye
  finally
    typist.bye
  e.killAll #[name]

/-- What `sigkillRun` saw of a process SIGKILL reached: whether it started, how it ended, and when
the look that saw it end returned. -/
structure Sigkill where
  /-- The process said it was up, with every other signal it can be sent ignored. -/
  up : Bool
  /-- How it ended, as its parent sees it; `running` when it outlived the hang guard. -/
  how : Os.Shell.Reaped
  /-- Milliseconds from the signal to the end of the look that saw it end. -/
  ms : Nat

/-- SIGKILL a process that sleeps (`sleeping`) or keeps a CPU busy (any other `kind`), each
ignoring SIGHUP, SIGINT, SIGQUIT and SIGTERM, and watch it end under the hang guard. It is this
run's own child, on pipes the run keeps (`startKept`), left unreaped until the run has looked, so
its end shows as it happens. That it ends within a second, far within the hang bound its claim
states (`Signal.Ends`), is a matter of time, which the perf suite reports. -/
def sigkillRun (kind : String) : IO Sigkill := do
  let body := if kind == "sleeping" then "exec sleep 600" else "while :; do :; done"
  let child ← startKept "/bin/sh" #["-c", s!"trap '' HUP INT QUIT TERM; echo up; {body}"] false
  try
    -- its first line, which it writes before it sleeps or spins
    let mut said := ByteArray.empty
    while !said.toList.contains 10 do
      let some chunk ← Os.Shell.read child.output 64 | break
      said := said ++ chunk
    let up := ((String.fromUTF8? said).getD "").trimAscii.toString == "up"
    discard <| Os.Shell.signalChild child.pid 9
    let sent ← Os.Shell.monotonicMs
    discard <|
        await s!"the {kind} process SIGKILL reached to end"
          (return (← Os.Shell.peekNohang child.pid) != .running)
    let ms := (← Os.Shell.monotonicMs) - sent
    return { up, how := ← Os.Shell.peekNohang child.pid, ms }
  finally
    retireKept child

/-- SIGKILL ends a process that ignores every other signal, killed by signal 9: one that sleeps
and one that keeps a CPU busy (`sigkillRun`). -/
private def sigkillChecks : IO Unit := do
  for kind in ["sleeping", "busy"] do
    let run ← sigkillRun kind
    expect (run.up && run.how == .signaled 9)
        s!"SIGKILL ends a {kind} process that ignores every other signal ({repr run.how})"

/-- A daemon an earlier linger started, or an ending one, at `socketPath`, for one connection.
`level-2` answers `info` as a daemon at wire level 2 does, with `wire` 2, and refuses the attach of
this level as a message it does not know; `newer` answers `info` as the daemon of a newer linger
would, at the wire level after this one's; `unleveled` answers `info` with no level, and drops the
attach without a reply, as a daemon from before `wire` did; `silent` answers nothing, as a stopped
daemon; `ending` answers `info` as this linger's daemon does, then, at the attach, is gone, its
socket removed and the attach's connection closed with nothing sent, as an ending daemon closes the
connections it has not let attach; and `ended` answers `info` as this linger's daemon does of a
session whose program exited with 7, tells the attach so, as that daemon lets an attach in while it
holds the name, and is gone. It ends once the client leaves: 0 when neither an attach nor a word of
typing came, 3 when an attach did, 4 when the client said that its person typed, or bytes under that
word's tag, and no attach, and 1 when no client came or the client never left. -/
def olderDaemon (socketPath readyPath mode : String) : IO UInt32 := do
  let lfd ← Os.Shell.unixListen socketPath
  Os.Shell.setNonblock lfd
  try
    IO.FS.writeFile readyPath "ready"
    let some fd ← acceptWithin lfd hangMs | return 1
    try
      let fields :=
        "pid\t1\ncmd\tfixture\n" ++
          match mode with
          | "level-2" => "wire\t2\n"
          | "newer" => s!"wire\t{Linger.Session.Wire.protocol + 1}\n"
          | "ending" => s!"wire\t{Linger.Session.Wire.protocol}\n"
          | "ended" => s!"wire\t{Linger.Session.Wire.protocol}\nexit\t7\n"
          | _ => ""
      let send (m : Linger.Session.Wire.Msg) : IO Unit := do
        -- a client that refused may close before the last write
        try
          Linger.Session.Shell.Client.sendMsg fd m
        catch _ =>
          pure ()
      let mut dec : Linger.Session.Wire.Decoder := {}
      let mut attached := false
      let mut typed := false
      let deadline := (← Os.Shell.monotonicMs) + hangMs
      while (← Os.Shell.monotonicMs) < deadline do
        let revs ← Os.Shell.poll #[fd] #[Os.Shell.POLLIN] 100
        if revs[0]! &&& (Os.Shell.POLLIN ||| Os.Shell.POLLHUP ||| Os.Shell.POLLERR) == 0 then
          continue
        -- a client that left closes the connection or resets it
        let received ←
          try
            Os.Shell.read fd 65536
          catch _ =>
            pure none
        let some bytes := received | return if attached then 3 else if typed then 4 else 0
        let (next, msgs) := dec.feed bytes.toList
        dec := next
        for m in msgs do
          match m with
          | .info =>
            if mode != "silent" then
              send (.infoReply fields.toUTF8.toList)
              send .done
          | .typed | .unknown 0 _ =>
            typed := true
          | .attach _ _ _ =>
            attached := true
            if mode == "level-2" then
              send (.err "unknown message".toUTF8.toList)
            if mode == "ended" then
              send (.ended (.exited 7))
            if mode == "ending" || mode == "ended" then
              IO.FS.removeFile socketPath
              return 3
          | _ =>
            pure ()
      return 1
    finally
      Os.Shell.close fd
  finally
    Os.Shell.close lfd

/-- What an attach of a session whose daemon an earlier linger started showed (`olderRun`). -/
private structure OlderRun where
  /-- The attach's exit status; `-1` when it outlived the hang guard. -/
  code : Int64
  /-- What it printed, read to its end of file. -/
  output : ByteArray
  /-- How the fixture daemon ended: 0 when it was sent no attach. -/
  served : Option UInt32

/-- Run `action` beside the fixture daemon of the session `name`, an earlier linger's, which
answers as `mode` says (`--older-daemon`): what `action` gave, and how the fixture ended. -/
private def besideOlder {α : Type} (e : Env) (name mode : String) (action : IO α) :
    IO (α × Option UInt32) := do
  let socketPath := s!"{e.dir}/{name}.sock"
  let readyPath := s!"{e.dir}/{name}.ready"
  let app := (← IO.appPath).toString
  let server ←
    launch
        (IO.Process.spawn
          { cmd := app, args := #["--older-daemon", socketPath, readyPath, mode], stdout := .null,
            stderr := .null })
  try
    unless ← await s!"{readyPath} to exist" (System.FilePath.pathExists readyPath) do
      throw (IO.userError s!"older daemon {name} did not become ready")
    let got ← action
    return (got, ← awaitProcess server s!"the daemon of {name} to end")
  finally
    reapOrKill server 0
    for path in [socketPath, readyPath] do
      try
        IO.FS.removeFile path
      catch _ =>
        pure ()

/-- Attach, with `options`, to the session `name`, whose fixture daemon, an earlier linger's,
answers `info` as `mode` says (`--older-daemon`). -/
private def olderRun (e : Env) (name mode : String) (options : Array String) : IO OlderRun := do
  let ((code, output), served) ←
    besideOlder e name mode do
        let client ← e.spawn (#["attach"] ++ options ++ #[name])
        try
          -- refused, the client exits, so this reads to its end of file
          let output ← drain client.fd hangMs
          return (← client.awaitExit s!"the attach of {name} to exit", output)
        finally
          client.bye
  return { code, output, served }

/-- What a command did in a terminal beside the fixture daemon of a session, an earlier linger's,
that answers it nothing more (`olderLeft`). -/
private structure OlderLeft where
  /-- Whether it said what it says as it waits. -/
  told : Bool
  /-- How it ended, once ^C interrupted it. -/
  ended : Option Os.Shell.Reaped
  /-- How the fixture ended: 0 when it was sent neither an attach nor input. -/
  served : Option UInt32

/-- Run `linger` with `args` in a terminal beside the fixture daemon of the session `name`, an
earlier linger's, which answers as `mode` says (`--older-daemon`), wait for it to say `says`, as it
waits for that daemon, and interrupt it with ^C, as a person who leaves it does. -/
private def olderLeft (e : Env) (name mode : String) (args : Array String) (says : String) :
    IO OlderLeft := do
  let command := s!"linger {" ".intercalate args.toList}"
  let ((told, ended), served) ←
    besideOlder e name mode do
        let client ← e.spawn args
        try
          let told ←
            client.awaitText (← IO.mkRef ByteArray.empty) (hasText · says) (what :=
                s!"{command} to say that it waits")
          client.type "\x03"
          return (told, ← client.awaitEnding s!"{command} to end once interrupted")
        finally
          client.bye (sendDetach := false)
  return { told, ended, served }

/-- A session whose daemon an earlier linger started, which cannot hand its session over, is
refused, by a writable attach and by a watcher alike, as linger's client words it of the session and
its level (`Linger.App.client.refusal`), and is sent no attach: a level-2 daemon refuses the attach
of this level as a message it does not know, and one from before the level was reported drops it
without a reply, so an attach sent blind shows a bare refusal or waits for the detach key. Of a
daemon that answers nothing, an attach says that it waits, and waits until it does or the person
leaves it with ^C, having sent no attach (`answers_true`). An attach that types to a session with no
keyboard whose daemon says that the session ended is not refused for the keyboard: the daemon lets
it in, as it does any attach while it holds the name, and the attach says how the session ended. -/
def olderDaemonChecks (e : Env) : IO Unit := do
  for (mode, said, options) in
    [("level-2", fun name => Linger.App.client.refusal name [("wire", "2")], #[]),
      ("unleveled", fun name => Linger.App.client.refusal name [], #[]),
      ("newer", fun name =>
        Linger.App.client.refusal name [("wire", toString (Linger.Session.Wire.protocol + 1))],
        #[]),
      ("level-2", fun name => Linger.App.client.refusal name [("wire", "2")], #["--read-only"])] do
    let name := s!"older-{mode}{if options.isEmpty then "" else "-watched"}"
    let run ← olderRun e name mode options
    expect
        (run.code == 1 && hasText run.output s!"linger: session '{name}'" &&
          hasText run.output (said name) &&
          run.served == some 0)
        s!"attach {String.intercalate " " (options.toList ++ [name])} refuses a daemon an older \
          linger started, naming the session and its level, and without attaching (exit \
          {run.code}, daemon {run.served})"
  let name := "older-silent"
  let left ← olderLeft e name "silent" #["attach", name] (Linger.App.client.waitingSays name false)
  expect (left.told && left.ended == some (.signaled 2) && left.served == some 0)
      s!"an attach to a daemon that answers nothing says that it waits, and waits until ^C ends it, \
        having sent no attach (told={left.told}, {repr left.ended}, daemon {left.served})"
  let name := "older-ended"
  let run ← olderRun e name "ended" #[]
  expect
      (hasText run.output s!"session '{name}' ended (status 7)" &&
        !hasText run.output (Linger.App.Api.noKeyboard name) &&
        run.served == some 3)
      s!"an attach that types to a session with no keyboard whose daemon says that it ended is let \
        in and says how the session ended, not that nothing can be typed there (exit {run.code}, \
        daemon {run.served})"

/-- What `olderSendChecks` types. -/
private def olderTyped : String := "echo older\n"

/-- Send `olderTyped` to the session `name`, whose fixture daemon answers as `mode` says
(`--older-daemon`): the send's exit status and what it said on standard error, `none` when it
outlived the hang guard, and how the fixture ended. -/
private def olderSend (e : Env) (name mode : String) :
    IO (Option (UInt32 × String) × Option UInt32) :=
  besideOlder e name mode do
    return (← e.cliTimeout #["send", name, olderTyped]).map fun (code, _, err) => (code, err)

/-- A send to a session with no keyboard asks its daemon only what it is, an `info` request, and
types nothing: it is refused, as linger's client answers and says it (`sendAnswer`), by a daemon of
another wire level, naming the session and its level, and by one of this level that keeps no
keyboard, saying so; and at one that answers nothing, as a stopped daemon, it says that nothing
answers for the session yet, and waits, until the person leaves it with ^C. -/
private def olderSendChecks (e : Env) : IO Unit := do
  for (mode, why, what) in
    [("level-2", fun name => Linger.App.client.refusal name [("wire", "2")],
        "is refused by a daemon an older linger started, naming the session and its level"),
      ("unleveled", fun name => Linger.App.client.refusal name [],
        "is refused by a daemon that names no level, naming the session"),
      ("ending", Linger.App.Api.noKeyboard,
        "is refused by a daemon that keeps no keyboard, saying so")] do
    let name := s!"older-{mode}"
    let (code, said) := sendAnswer name olderTyped.utf8ByteSize (.refused (why name))
    let (answer, served) ← olderSend e name mode
    expect ((answer.any fun (rc, err) => rc == code && has err said) && served == some 0)
        s!"a send to {name} {what}, sending its daemon nothing \
          ({answer.map fun (code, err) => (code, err.trimAscii.toString)}, daemon {served})"
  let name := "older-silent"
  let left ←
    olderLeft e name "silent" #["send", name, olderTyped] (Linger.App.client.waitingSays name false)
  expect (left.told && left.ended == some (.signaled 2) && left.served == some 0)
      s!"a send to {name} says that it waits at a daemon that answers nothing, and, left with ^C, \
        has sent it nothing (told={left.told}, {repr left.ended}, daemon {left.served})"

/-- An attach that types to a session with no keyboard, here one whose keyboard's file is gone,
which took a line until then, is refused as a send there is, saying that nothing can be typed there
(`Api.noKeyboard`): what is typed goes on the keyboard alone, and never over the wire. The session
goes on, and a read-only attach shows it. -/
private def keylessChecks (e : Env) : IO Unit := do
  let name := "keyless"
  try
    e.typeIn name #["echo KEYLESS-$((40+2))"]
    let up ← e.awaitCapture name "KEYLESS-42"
    -- the path: the file removed is the session's keyboard, which took a line until then
    let took := (← (e.line name >>= Os.Shell.close).toBaseIO).toOption.isSome
    IO.FS.removeFile s!"{e.dir}/{name}.keys"
    let client ← e.spawn #["attach", name]
    let (code, said) ←
      try
        -- refused, the client exits, so this reads to its end of file
        let said ← drain client.fd hangMs
        pure (← client.awaitExit s!"the attach of {name} to exit", said)
      finally
        client.bye (sendDetach := false)
    let kept := (← e.info name "clients") == some "0"
    let watcher ← e.spawn #["attach", "--read-only", name]
    let (shown, left) ←
      try
        let shown ← watcher.awaitNeedle "KEYLESS-42"
        watcher.detach
        pure (shown, ← watcher.awaitExit s!"the watcher of {name} to exit")
      finally
        watcher.bye (sendDetach := false)
    expect
        (up && took && code == 1 && hasText said (Linger.App.Api.noKeyboard name) && kept &&
          shown &&
          left == 0)
        s!"an attach that types to a session with no keyboard, {name}.keys removed, is refused, \
          saying that nothing can be typed there, and a read-only attach shows the session (took a \
          line {took}, exit {code}, said \
          {((String.fromUTF8? said).getD "").trimAscii.toString.quote}, {kept}, {shown}, watcher \
          {left})"
  finally
    e.killAll #[name]

/-- A start whose keyboard cannot be made, a directory standing where its socket goes, starts no
program: it answers as a start that linger could not make (`Process.unsaved`), saying why, in the
system's words (`Daemon.keyboardWhy`), and its daemon leaves nothing behind, no socket, record, log
or lock, the directory standing as it was; and the same start, once the directory is gone, starts
the session, with a keyboard. In a directory of its own (`Env.apart`), where nothing else is. -/
private def unboundChecks (e : Env) : IO Unit := do
  let name := "unbound"
  let keys := s!"{e.dir}/{name}.keys"
  let ran := s!"{e.dir}/{name}.ran"
  let start := #["start", name, "/bin/sh", "-c", s!": > {shellQuote ran}; exec sleep 600"]
  -- what the directory holds that is no directory: nothing before the start
  let held : IO (List String) := do
    return ((← entriesBelow (System.FilePath.mk e.dir)).toList.filter (·.2 != .dir)).map
        (·.1.toString)
  try
    let empty := (← held).isEmpty
    IO.FS.createDir keys
    let (code, _, said) ← e.cli start
    let clean ← await s!"the daemon of {name} to leave nothing behind" (return (← held).isEmpty)
    let left ← held
    let stands ← System.FilePath.isDir keys
    IO.FS.removeDir keys
    let (again, _, _) ← e.cli start
    let runs ← await s!"the program of {name} to run" (System.FilePath.pathExists ran)
    let typed := (← (e.line name >>= Os.Shell.close).toBaseIO).toOption.isSome
    expect
        (empty && code == Linger.Session.process.unsaved.code &&
          has said
            s!"linger: session '{name}' did not start: {Linger.Session.Shell.Daemon.keyboardWhy ""}" &&
          clean &&
          stands &&
          again == 0 &&
          runs &&
          typed)
        s!"a start whose keyboard cannot be made, a directory standing at {name}.keys, starts no \
          program, answers as a start linger could not make, saying why, and leaves nothing \
          behind, and the same start, the directory gone, starts the session, with a keyboard \
          (exit {code}: {said.trimAscii.toString.quote}; left {left}, the directory stands \
          {stands}; then exit {again}, runs {runs}, takes a line {typed})"
  finally
    e.killAll #[name]

/-- A session whose daemon closes the attach's connection before it lets the attach in, as an
ending daemon closes the connections it has not let attach, is looked at again, by a writable attach
and a watcher alike: the attach shows the screen the program left and, once it is let go, says how
the session ended, never that the connection was lost. The daemon is the `ending` fixture, which
answers `info` as this linger's does, in the place of a session that ended. -/
private def unletChecks (e : Env) : IO Unit := do
  for options in [#[], #["--read-only"]] do
    let name := s!"unlet{if options.isEmpty then "" else "-watched"}"
    let script := "printf 'unlet-ready'; read a; echo unlet-$((6*7)); exit 6"
    let (rc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", script]
    let ready ← e.awaitCapture name "unlet-ready"
    let _ ← e.cli #["send", name, "\r"]
    let (waitRc, _, _) ← e.cli #["wait", name]
    -- the session's holder removes its socket and lets the name go last, after its worker ended,
    -- so the fixture binds there once it has
    let gone ← e.letGo name
    let socketPath := s!"{e.dir}/{name}.sock"
    let readyPath := s!"{e.dir}/{name}.ready"
    let app := (← IO.appPath).toString
    let server ←
      launch
          (IO.Process.spawn
            { cmd := app, args := #["--older-daemon", socketPath, readyPath, "ending"],
              stdout := .null, stderr := .null })
    try
      let listening ← awaitListening server readyPath s!"the fixture daemon of {name}"
      let client ← e.spawn (#["attach"] ++ options ++ #[name])
      try
        let shown ← client.awaitNeedle "unlet-42"
        client.detach
        let told ← drainStr client.fd hangMs
        let code ← client.awaitExit s!"the attach of {name} to exit"
        let served ← awaitProcess server s!"the daemon of {name} to end"
        expect
            (rc == 0 && ready && waitRc == 6 && gone && listening && shown &&
              has told s!"session '{name}' ended (status 6)" &&
              !has told "lost" &&
              served == some 3)
            s!"attach {String.intercalate " " (options.toList ++ [name])}, whose daemon closes the connection before it lets the attach in, looks again, shows the screen the program left and says how the session ended (exit {code}, daemon {served})"
      finally
        client.bye (sendDetach := false)
    finally
      reapOrKill server 0
      for path in [socketPath, readyPath] do
        try
          IO.FS.removeFile path
        catch _ =>
          pure ()

/-- How many times `needle` occurs in `hay`, counting overlapping occurrences. -/
private def occurrences (needle : List UInt8) : List UInt8 → Nat
  | [] => 0
  | hay@(_ :: rest) => (if needle.isPrefixOf hay then 1 else 0) + occurrences needle rest

/-- The window title a terminal shows once it has been written `out`. -/
private def titleOf (out : ByteArray) : String := ((Vt.Vt.init 80 24).feed out.toList).windowTitle

/-- Three samples more that the client `c` attached in `e` takes, each shown in its title, which
counts the attention of each local session (`Status.summary`), so that the notifications of each
are in `out` once the next is: `alert-tick`, which nobody looks at, twice gains lines of history
and loses them to a look, and the client's title counts it unread, then not, then unread, then
not, each once a sample has read the change: four samples at least, the fourth showing that the
third's notifications came. `counted` is the summary of the other sessions' attention, which
stays as it is meanwhile. -/
private def threeSamples (e : Env) (c : Client) (out : IO.Ref ByteArray)
    (counted : List Linger.Display.Status.Attention) : IO Bool := do
  let unread := Linger.Display.Status.summary (counted ++ [.unread])
  let read := Linger.Display.Status.summary counted
  let shows (summary : String) (what : String) : IO Bool :=
    c.awaitText out (fun o => (titleOf o).endsWith summary) (what := what)
  let mut all := true
  for round in [0:2] do
    let _ ← e.cli #["send", "alert-tick", "seq 1 100\n"]
    all := all && (← shows unread s!"the title to count alert-tick unread ({round})")
    let _ ← e.cli #["capture", "alert-tick"]
    all := all && (← shows read s!"the title to count alert-tick read ({round})")
  return all

/-- The notification texts of the OSC 9 sequences in `out`, in order, for a failure's message. -/
private def notified : List UInt8 → List String
  | [] => []
  | rest@(_ :: tail) =>
    let osc9 : List UInt8 := [0x1B, 0x5D, 0x39, 0x3B]
    if osc9.isPrefixOf rest then
      let body := (rest.drop osc9.length).takeWhile (fun b => b != 0x07 && b != 0x1B)
      (String.fromUTF8? (ByteArray.mk body.toArray)).getD "?" :: notified tail
    else notified tail

/-- A client attached to one session tells its terminal, with one OSC 9 desktop notification,
`<name>: <its notification's text, or bell>`, when another local session begins to ask: once per
ask, so again only after a look cleared the ask and the session asked anew; never for its own
session, whose bell its terminal hears as it rings; and never for a session that already asked
when it attached, which its title counts once a sample reads its ask, however late its end record
says it. -/
def alertChecks (e : Env) : IO Unit := do
  let asks := Linger.Display.Status.attentionName .asked
  e.typeIn "alert-early" #["printf", "'\\a'"]
  e.typeIn "alert-other" #["true"]
  e.typeIn "alert-tick" #["true"]
  -- the listing asks the daemon, while a sample reads the end record, which may say the ask
  -- later: an ask that began before the attach is no news, however late its record says it
  let early ←
    await "alert-early to be listed as asking"
        (return (← e.field "alert-early" "attention") == some asks)
  let c ← e.spawn #["attach", "alert-own"] 80 24
  let out ← IO.mkRef ByteArray.empty
  try
    let attached ← e.awaitClients "alert-own" 1
    -- the title counts the early ask once a sample reads it, and no sample tells of it
    let counted := Linger.Display.Status.summary [.asked]
    c.type "echo own-$((1+1))\r"
    let titled ← c.awaitText out (hasText · counted)
    c.type "printf '\\a'; echo own-$((2+2))\r"
    let rang ← c.awaitText out (hasText · "own-4")
    let _ ← e.cli #["send", "alert-other", "printf '\\a'\n"]
    let told := Linger.Display.Alert.notification "alert-other" ""
    let once ← c.awaitText out (hasBytes · told)
    -- three samples more, in which a repeat would show, however long a loaded host makes them
    let sampled ← threeSamples e c out [.asked, .asked]
    let first := (← out.get).toList
    let osc9 := [0x1B, 0x5D, 0x39, 0x3B]
    expect
        (early && attached && titled && rang && once && sampled && occurrences osc9 first == 1 &&
          occurrences told first == 1)
        s!"an attached client tells its terminal once that another session asks, and never of its \
          own or of one that asked before it attached ({notified first})"
    -- a look clears the ask; asking anew is a new ask
    let _ ← e.cli #["capture", "alert-other"]
    let cleared ←
      await "alert-other to be listed as asking no longer"
          (return (← e.field "alert-other" "attention") != some asks)
    -- the client samples the cleared ask before the next one, as its title shows, which counts
    -- the early ask alone again
    let mark := (← out.get).size
    let resampled ← c.awaitText out (hasText · counted) (start := mark)
    let _ ← e.cli #["send", "alert-other", "printf '\\033]9;review ready\\033\\\\'\n"]
    let again := Linger.Display.Alert.notification "alert-other" "review ready"
    let anew ← c.awaitText out (hasBytes · again)
    -- three samples more, in which a repeat of the new ask would show
    let resampledAgain ← threeSamples e c out [.asked, .asked]
    let all := (← out.get).toList
    expect
        (cleared && resampled && anew && resampledAgain && occurrences osc9 all == 2 &&
          occurrences again all == 1)
        s!"an ask after a look is told again, with its notification's text ({notified all})"
  finally
    c.bye
  e.killAll #["alert-early", "alert-other", "alert-own", "alert-tick"]

/-- Every regular file under `dir`, at any depth, whose bytes hold `needle`. A file that goes
between the walk and the read, as a temporary file a save renames does, holds nothing. -/
private def filesHolding (dir : System.FilePath) (needle : String) : IO (List String) := do
  let mut found := []
  for path in ← dir.walkDir do
    let bytes ←
      try
        if (← path.symlinkMetadata).type == .file then
          IO.FS.readBinFile path
        else
          pure ByteArray.empty
      catch _ =>
        pure ByteArray.empty
    if hasText bytes needle then
      found := found ++ [path.toString]
  return found

/-- Input is never recorded: a line a person types to a program that turned echo off reaches the
program, which shows it changed, and no file under the state directory, no capture and no
`capture --history` holds it, neither once the last client detached, which saves the session's
checkpoint, nor once a kill left its end record. -/
def secretChecks (e : Env) : IO Unit := do
  let secret := "sesame-7c1f"
  let _ ←
    e.cli
        #["start", "secret", "sh", "-c",
          "stty -echo; echo ready-$((1+1)); read -r x; printf '\\n%s\\n' \"$x\" | tr a-z A-Z; \
            sleep 600"]
  let c ← e.spawn #["attach", "secret"] 80 24
  let ready ← c.awaitNeedle "ready-2"
  c.type (secret ++ "\r")
  let received ← c.awaitNeedle "SESAME-7C1F"
  c.detach
  let _ ← e.awaitClients "secret" 0
  c.bye (sendDetach := false)
  let saved ← awaitPath s!"{e.dir}/secret.ckpt"
  let held ← filesHolding e.dir secret
  let screen ← e.out #["capture", "secret"]
  let history ← e.out #["capture", "--history", "secret"]
  expect (ready && received && has history "SESAME-7C1F")
      "a line typed with echo off reaches the program"
  expect (saved && held.isEmpty && !has screen secret && !has history secret)
      s!"no checkpoint, file or capture holds the typed line: {held}"
  let _ ← e.cli #["kill", "secret"]
  let ended ← awaitPath s!"{e.dir}/secret.end"
  let held ← filesHolding e.dir secret
  expect (ended && held.isEmpty) s!"nor does the end record a kill leaves: {held}"

/-- A client's death costs its own client (`stops_exactly`): a client killed with SIGKILL while
its repaint streams, its terminal unread so that the repaint waits on it, leaves the roster alone,
the session runs on, and a client attached alongside it keeps receiving the session's output. The
history holds rows long enough that their repaint outgrows the buffers between the two. -/
def deathChecks (e : Env) : IO Unit := do
  let row := String.join (List.replicate 7 "0123456789")
  e.typeIn "dies" #["yes", row, "| head -n 20000; echo printed-$((6*7))"]
  let printed ←
    await "a capture of dies to show printed-42"
        (return has (← e.out #["capture", "dies"]) "printed-42")
  let keeper ← e.spawn #["attach", "dies"] 80 24
  let shown ← keeper.awaitNeedle "printed-42"
  let dying ← e.spawn #["attach", "dies"] 80 24
  let joined ← e.awaitClients "dies" 2
  discard <| Os.Shell.signalChild dying.pid 9
  let killed ← dying.ending
  dying.bye (sendDetach := false)
  let left ← e.awaitClients "dies" 1
  let running := (← e.info "dies" "pid").isSome
  keeper.type "echo after-$((6*7))\r"
  let heard ← keeper.awaitNeedle "after-42"
  expect (printed && joined && killed.isSome && left && running)
      "a client killed while its repaint streams leaves the roster alone, and its session runs on"
  expect (shown && heard) "a client attached beside one that was killed keeps receiving output"
  keeper.bye
  e.killAll #["dies"]

/-- A connection's end: through the daemon's own interpreter (`closeFeedback`), and a live client's
death (`deathChecks`). -/
def closeChecks (e : Env) : IO Unit := do
  closeFeedback e
  deathChecks e

/-- What `stubbornKillRun` saw: how the two kills went (`Env.endByForce`), and whether a second one
ended the session by force. -/
structure StubbornKill where
  /-- How the two kills went. -/
  forced : Forced
  /-- The first kill waited, the second and then the first returned 0, and the session's record
  says SIGKILL ended its program. -/
  killed : Bool

/-- Kill a session whose program ignores the hang-up and SIGTERM, which ends only once a second kill
ends it by force: how long that one takes is a claim about time, which the perf suite reports. -/
def stubbornKillRun (e : Env) : IO StubbornKill := do
  let name := "stubborn-kill"
  let trapFile := s!"{e.dir}/{name}.trapped"
  e.typeIn name #[s!"exec sh -c \"trap '' HUP TERM; : > {trapFile}; {whileExists trapFile}\""]
  let trapped ← awaitPath trapFile
  let forced ← e.endByForce name
  let record := (← e.reading name #["ls", "--porcelain", name]).out
  return { forced,
           killed :=
             trapped && forced.waited && forced.first == some 0 && forced.second == some 0 &&
               has record "\"signal\":9" }

/-- A program that ignores the hang-up a kill sends, and SIGTERM, runs on, the kill waiting for it
and saying so, until a second kill ends it by force; and both then answer that the session ended
(`stops_exactly`, `kill_waits_for_program`). -/
private def stubbornKillChecks (e : Env) : IO Unit := do
  let stubborn ← stubbornKillRun e
  expect stubborn.killed
      s!"a second kill ends by force a program that ignores the first one's hang-up, and both \
        answer 0 (waited {stubborn.forced.waited}, exits {stubborn.forced.first} and \
        {stubborn.forced.second})"

/-- A program that is stopped, as one a person suspended, hears a kill's hang-up all the same, since
a kill sends its group SIGCONT after it (`stops_exactly`): it saves what it holds and ends by
itself. -/
private def stoppedKillChecks (e : Env) : IO Unit := do
  let name := "stopped-kill"
  let heard := s!"{e.dir}/{name}.heard"
  let script := s!"trap ': > {heard}; exit 6' HUP; echo set-$((40+2)); kill -STOP $$; sleep 600"
  let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", script]
  let set ← e.awaitCapture name "set-42"
  let halted ←
    match ← e.program name with
    | some program =>
      try
        await s!"the program of {name} to stop itself" (stopped program.pid)
      finally
        program.close
    | none =>
      pure false
  let forced ← e.endByForce name
  let record := (← e.reading name #["ls", "--porcelain", name]).out
  expect
      (startRc == 0 && set && halted && forced.first == some 0 && forced.second.isNone &&
        (← System.FilePath.pathExists heard) &&
        has record "\"exit\":6")
      s!"a kill's hang-up reaches a program that is stopped, which ends by itself (stopped \
        {halted}, exits {forced.first} and {forced.second}, {record.trimAscii})"

/-- `wait` and `kill`: a wait returns the program's status, or how a signal ended it, and a kill
returns once its session has ended, leaving the jobs that outlive a hang-up running and discarding
a saved session with no daemon. A program that takes its time to end or ignores the hang-up, and
what a program leaves behind, are other checks' (`savingKillChecks`, `stubbornKillChecks`,
`stoppedKillChecks`, `groupExitChecks`, `groupWaitChecks`). -/
private def waitChecks (e : Env) : IO Unit := do
  -- 7. wait returns the exit status. `typeIn` types its command into the session
  -- shell, so the command must `exec` to make its status the shell's. The status is the
  -- program's, which no wait can return before the program has exited with it.
  e.typeIn "w2" #["exec sh -c \"sleep 0.5; exit 7\""]
  let (rc, _, _) ← e.cli #["wait", "w2"]
  expect (rc == 7) s!"wait blocks until exit and returns status (rc={rc})"
  -- A death by signal reads as 128 plus its number, and wait says which signal it was.
  e.typeIn "w3" #["exec sh -c 'sleep 0.5; kill -TERM $$'"]
  let (termRc, _, termErr) ← e.cli #["wait", "w3"]
  expect (termRc == 143 && has termErr "killed by signal 15")
      s!"wait reports a death by signal (rc={termRc})"
  -- The session ends with its program, even while a background job holds its terminal, and the
  -- job, of an interactive shell with job control, runs on.
  let job4 := s!"{e.dir}/w4.job"
  e.typeIn "w4" #[s!"sleep 600 & {recordJob e.dir "w4.job"}; exec sh -c 'sleep 0.5; exit 3'"]
  let waited ← e.cliTimeout #["wait", "w4"] hangMs
  let left4 ← pidAt job4
  let runs4 ← runs left4
  if let some pid := left4 then
    discard <| e.signalOwn pid 9
  expect (waited.map (·.1) == some 3 && runs4)
      "a session ends with its program while a background job holds its terminal, and the job runs on"
  -- A session that ended with nobody waiting still answers, from its name's end record, and
  -- stays listed as ended with its status.
  e.typeIn "w5" #["exec sh -c 'exit 37'"]
  let ended ←
    await "w5 to be listed as ended with status 37, its daemon gone" do
        return (← e.state "w5") == .exitedBad && (← e.field "w5" "exit") == some "37" &&
            !(← System.FilePath.pathExists s!"{e.dir}/w5.sock")
  let (lateRc, _, _) ← e.cli #["wait", "w5"]
  let (infoRc, lateInfo, _) ← e.cli #["ls", "--porcelain", "w5"]
  expect (ended && lateRc == 37 && infoRc == 0 && has lateInfo "\"exit\":37")
      s!"an ended session's record answers wait and info (rc={lateRc})"
  let (neverRc, _, neverErr) ← e.cli #["wait", "w-never"]
  expect (neverRc == 127 && has neverErr "no session") "wait on a name no session took exits 127"
  let (bothRc, _, _) ← e.cli #["wait", "w3", "w5"]
  expect (bothRc == 37) s!"wait reports the last of several sessions (rc={bothRc})"
  unseenChecks e
  finalChecks e
  -- `wait` takes no time limit of its own: `timeout` composes with it, which stops the wait
  -- with 124 and leaves the session running, and `--timeout` is a usage error. Its program
  -- runs for 30 s, so a 124 says the limit, not the program, ended the wait.
  e.typeIn "w6" #["exec sleep 30"]
  let (optionRc, _, optionErr) ← e.cli #["wait", "--timeout", "0.5", "w6"]
  expect (optionRc == 2 && has optionErr "usage: linger wait")
      s!"wait takes no --timeout of its own (rc={optionRc})"
  -- what `timeout 0.5 linger wait w6` relies on: a wait that SIGTERM stops ends at once, and
  -- the session runs on
  let waiter ←
    launch
        (spawnGuarded
          { cmd := e.bin, args := #["wait", "w6"], env := e.procEnv, stdin := .null,
            stdout := .null, stderr := .null })
  -- the signal stops a wait in progress only once the wait has connected to the session
  let looked ←
    await "the wait of w6 to connect to its daemon" do
        return (← socketsHeld waiter.pid).any (· > 0)
  discard <| Os.Shell.signalChild waiter.pid 15
  let limitRc ← awaitProcess waiter "the wait SIGTERM stopped to end"
  let running := (← e.info "w6" "pid").isSome
  expect (looked && limitRc == some (128 + 15) && running)
      s!"timeout's SIGTERM stops a wait at once and leaves the session running (rc={limitRc})"
  -- kill returns once the session has ended, and the record says how: by its hangup.
  let holder ← e.holderPid "w6"
  let (killRc, _, _) ← e.cli #["kill", "w6"]
  let (_, killedInfo, _) ← e.cli #["ls", "--porcelain", "w6"]
  expect (killRc == 0 && has killedInfo "\"signal\":1")
      s!"kill returns once the session has ended (rc={killRc})"
  -- `ls w6` lists how the killed session ended, killed by its hangup, with nothing unread, as no
  -- session is left to look at once its last writes are over, and never `(busy)`
  -- (`named_as_listed`)
  settled "w6" holder
  let (killedRowRc, killedRow, _) ← e.cli #["ls", "w6"]
  let (_, killedInfo, _) ← e.cli #["ls", "--porcelain", "w6"]
  let killedRecord := (listingRecords killedInfo).find? (·.lookup "name" == some "w6")
  expect
      (killedRowRc == 0 && has killedRow "ended (killed by signal 1)" && !has killedRow "(busy)" &&
        killedRecord.map Linger.Display.Listing.statusOf == some ⟨.none, .exitedBad⟩ &&
        (killedRecord.bind (·.lookup "state")).isNone)
      s!"ls of a killed session lists how it ended, killed by its hangup, with nothing unread \
        (rc={killedRowRc}, {killedRow.trimAscii.toString}, {killedInfo.trimAscii.toString})"
  -- A job started with nohup outlives a kill of the shell that started it, whatever that shell
  -- passes on to its jobs as it ends, as bash passes a hang-up on.
  let job8 := s!"{e.dir}/w8.job"
  e.typeIn "w8" #[s!"nohup sleep 600 > /dev/null 2>&1 & {recordJob e.dir "w8.job"}"]
  let left8 ← pidAt job8
  let (nohupRc, _, _) ← e.cli #["kill", "w8"]
  let runs8 ← runs left8
  if let some pid := left8 then
    discard <| e.signalOwn pid 9
  expect (nohupRc == 0 && runs8)
      s!"a job started with nohup outlives a kill of its shell (rc={nohupRc}, runs on {runs8})"
  -- With no daemon, kill discards a saved session, and then finds none.
  let savedPath := s!"{e.dir}/w-saved.ckpt"
  IO.FS.writeBinFile savedPath
      (Linger.Session.Checkpoint.saveBytes ⟨Terminal.Vt.Vt.init 20 2, e.dir, [], none⟩)
  let (savedRc, _, _) ← e.cli #["kill", "w-saved"]
  let discarded := !(← System.FilePath.pathExists savedPath)
  let (absentRc, _, absentErr) ← e.cli #["kill", "w-saved"]
  expect (savedRc == 0 && discarded && absentRc == 127 && has absentErr "no session")
      "kill discards a saved session, then finds none"

/-- A transport loss is neither a detach nor a successful wait. -/
private def lossChecks (e : Env) (cols rows : UInt32) (receiver : Vt) (emptyTitle : List UInt8) :
    IO Unit := do
  -- A transport loss is neither a detach nor a successful wait.
  let lost ← e.spawn #["attach", "attach-lost"] cols rows
  let _ ← e.awaitClients "attach-lost" 1
  -- An unfinished image reaches the terminal as it streams (`openSixelCmd`);
  -- keep the child quiet afterwards so nothing completes it before handback.
  lost.type ("printf '\\033]2;hostile-lost\\007" ++ openSixelCmd ++ "'; exec sleep 600\r")
  let lostSeen ← IO.mkRef ByteArray.empty
  let _ ←
    lost.awaitText lostSeen
        (fun bytes =>
          let seen := receiver.feed bytes.toList
          has seen.windowTitle "hostile-lost" && !seen.atBoundary)
        (what := "the client of attach-lost to show the title and the unfinished image")
  let lostReceiver := receiver.feed (← lostSeen.get).toList
  expect (has lostReceiver.windowTitle "hostile-lost" && !lostReceiver.atBoundary)
      "connection loss: the receiver holds a nonempty title before an unfinished image"
  unless (← e.crashDaemon "attach-lost") do
    throw (IO.userError "attach-lost daemon did not crash")
  -- the client exits once its daemon is gone, so this reads to its end of file
  let lostBytes ← drainToEnd lost.fd "the client of attach-lost to end its output"
  let lostHanded := lostReceiver.feed lostBytes.toList
  let lostOut := String.fromUTF8? lostBytes |>.getD ""
  let lostCode ← lost.awaitExit "the client of attach-lost to exit"
  expect (lostCode == 1 && has lostOut "connection lost")
      "attach exits 1 when its daemon disappears"
  expect (hasBytes lostBytes emptyTitle && lostHanded.windowTitle.isEmpty && lostHanded.atBoundary)
      "connection loss clears the title after an unfinished image"
  lost.bye (sendDetach := false)
  e.typeIn "wait-lost" #["sleep", "600"]
  let waiter ←
    launch
        (spawnGuarded
          { cmd := e.bin, args := #["wait", "wait-lost"], env := e.procEnv, stdout := .null,
            stderr := .piped })
  -- a wait the crash finds waiting hears its daemon go, and one that starts after it finds the
  -- record of a running session whose daemon is gone; either answers 125, and the crash comes
  -- once the wait has connected to the session, or its guard has passed
  let _ ←
    await "the wait of wait-lost to connect to its daemon" do
        return (← socketsHeld waiter.pid).any (· > 0)
  unless (← e.crashDaemon "wait-lost") do
    throw (IO.userError "wait-lost daemon did not crash")
  let waitCode ← awaitProcess waiter "the wait of wait-lost to end"
  let waitErr ← waiter.stderr.readToEnd
  expect (waitCode == some 125 && has waitErr "outcome unknown")
      "wait exits 125, its outcome unknown, when the daemon disappears"

/-- However long a wait has lasted, the kill that ends its session tells it how the program ended,
and so does an attached client. The program ignores SIGHUP, so that a second kill ends it by force
(`Env.endByForce`), and the wait began longer ago than its patience for a name held with no daemon
answering. -/
private def patienceChecks (e : Env) (cols rows : UInt32) : IO Unit := do
  let trap10 := s!"{e.dir}/w10.trapped"
  e.typeIn "w10" #[s!"exec sh -c \"trap '' HUP; : > {trap10}; {whileExists trap10}\""]
  let trapped10 ← awaitPath trap10
  let longWaiter ←
    launch
        (spawnGuarded
          { cmd := e.bin, args := #["wait", "w10"], env := e.procEnv, stdout := .null,
            stderr := .piped })
  let viewer ← e.spawn #["attach", "--read-only", "w10"] cols rows
  let viewing ← e.awaitClients "w10" 1
  -- kept, a claim about time: the wait is older than its patience for a held name before the kill
  -- ends the session, which only that span passing makes it, and load only lengthens the span
  IO.sleep (Linger.App.Wait.heldNameMs + 1000).toUInt32
  let stillWaiting := (← longWaiter.tryWait).isNone
  let forced ← e.endByForce "w10"
  let longCode ← waitOrKill longWaiter hangMs
  let longErr ← longWaiter.stderr.readToEnd
  let viewerOut ← IO.mkRef ByteArray.empty
  let viewerTold ← viewer.awaitText viewerOut (hasText · "ended (killed by signal 9)")
  let viewerCode ← viewer.awaitExit
  viewer.bye (sendDetach := false)
  expect
      (trapped10 && stillWaiting && forced.first == some 0 && longCode == some 137 &&
        has longErr "killed by signal 9")
      s!"a wait older than its patience hears how the killed program ended (rc={longCode})"
  expect (viewing && viewerTold && viewerCode == 137)
      s!"an attached client hears how the killed program ended (rc={viewerCode})"

/-- How many bytes typed for the session `name` an attach that wrote `said` told that its daemon did
not take (`Linger.App.client.unsentSays`), none when it told of none. -/
private def toldUnsent (name said : String) : Option Nat :=
  (said.splitOn "linger: ").findSome? fun line =>
    ((line.splitOn " ").head?.bind String.toNat?).filter fun n =>
      has line (Linger.App.client.unsentSays name n)

/-- The process of the session `name` that takes what is typed at an attach, pinned, which the
caller closes: its holder, at the session's keyboard. -/
private def takerOf (e : Env) (name : String) : IO Os.Shell.Pin := do
  let some served ← e.served name | throw (IO.userError s!"no daemon answered for '{name}'")
  if let some worker := served.worker then
    worker.close
  return served.holder

/-- Type `mark` at an attach of the session `name`, which then leaves: whether the session let it in
and it left as asked. -/
private def typesAndLeaves (e : Env) (name mark : String) : IO Bool := do
  let client ← e.spawn #["attach", name]
  try
    let attached ← e.awaitClients name 1
    client.type mark
    client.detach
    discard <| drainToEnd client.fd s!"the attach of {name} that types {mark} to end its output"
    return attached && (← client.awaitExit s!"the attach of {name} that types {mark} to exit") == 0
  finally
    client.bye (sendDetach := false)

/-- How many bytes of a paste, each `a`, the program that writes what it reads to `path` read. -/
private def pastedInto (path : String) : IO Nat := do
  return (← IO.FS.readBinFile path).data.foldl (fun n b => if b == 0x61 then n + 1 else n) 0

/-- A paste, and a detach right after it, at an attach of a session that reads nothing of either,
its holder, which takes what is typed, stopped (`takerOf`), while the session's terminal is written
to: once the holder runs again, the session's program reads every byte of the paste but those the
attach said were not taken, as it says of those its line has no room for. A marker typed at another
attach (`typesAndLeaves`), once that client is gone and its paste read, ends what the program
reads. -/
private def leftPasteChecks (e : Env) (cols rows : UInt32) : IO Unit := do
  let name := "left-paste"
  let gotPath := s!"{e.dir}/{name}.got"
  let go := s!"{e.dir}/{name}.go"
  let wrote := s!"{e.dir}/{name}.wrote"
  -- what it writes at `go` is more than its terminal holds unread, so that the session has some of
  -- it by the time it is written
  e.typeIn name
      #[s!"stty raw echo; (while [ ! -e {go} ]; do sleep 0.05; done; seq 1 5000; : > {wrote}) & \
          exec cat > {gotPath}"]
  let held ← takerOf e name
  let client ← e.spawn #["attach", name] cols rows
  -- more than either reads of a connection in a round, and less than one holds on Linux
  let paste := ByteArray.mk (Array.replicate 100000 0x61)
  try
    let reading ←
      await s!"the program of {name} to read its terminal raw" (System.FilePath.pathExists gotPath)
    let attached ← e.awaitClients name 1
    unless ← held.signal Os.Shell.sigstop do
      throw (IO.userError s!"the daemon of '{name}' had ended before it could be stopped")
    unless ← await s!"the daemon of '{name}' to stop" (stopped held.pid) do
      throw (IO.userError s!"the daemon of '{name}' did not stop")
    let pasted ← client.put paste s!"the attach of {name} to take a paste"
    client.detach
    let said ←
      drainToEnd client.fd s!"the attach of {name} to end its output" (ms :=
          hangMs + Linger.Session.process.replyMs)
    let code ← client.awaitExit s!"the attach of {name} to exit"
    IO.FS.writeFile go ""
    -- a holder that runs reads what the program writes
    let continued ← held.signal Os.Shell.sigcont
    let written ← await s!"the program of {name} to write" (System.FilePath.pathExists wrote)
    let gone ← e.awaitClients name 0
    let told := (toldUnsent name (String.fromUTF8! said)).getD 0
    let read ←
      await s!"the program of {name} to read its paste"
          (return (← pastedInto gotPath) + told ≥ paste.size)
    let typed ← typesAndLeaves e name "Z"
    let marked ←
      await s!"the program of {name} to read the marker" do
          return (← IO.FS.readBinFile gotPath).data.contains 0x5A
    let taken ← pastedInto gotPath
    expect
        (reading && attached && pasted && code == 0 && written && continued && gone && read &&
          typed &&
          marked &&
          taken + told == paste.size)
        s!"a paste right before a detach reaches the program whole, but what the attach says did \
          not go (pasted {paste.size}, the program read {taken}, said {told}; exit {code})"
  finally
    discard <| held.signal Os.Shell.sigcont
    client.bye (sendDetach := false)
    e.killAll #[name]
    held.close

/-- Start the session `name` on a flood that waits to begin (`flooding`, `holdFlood`) and ends with
`mark`, its program `reads` beside it: whether it started. -/
private def floods (e : Env) (name : String) (file : String → String) (mark reads : String) :
    IO Bool := do
  holdFlood file
  return (← e.cli #["start", name, "/bin/sh", "-c", flooding file mark reads]).1 == 0

/-- Let the flood of the session `name` begin (`flooding`) and wait for it to write as many runs as
hold twice the most a session's worker keeps for a client that falls behind (`stallRuns`,
`outbufCap`), so that an attach whose terminal a check reads nothing of holds all it holds: whether
it did. -/
private def stalls (name : String) (file : String → String) : IO Bool := do
  discard <| (IO.FS.removeFile (file "hold")).toBaseIO
  await s!"the program of {name} to write more than a client that falls behind is kept" do
      return stallRuns outbufCap ≤ (← floodRuns file)

/-- End the flood of the session `name` (`flooding`) and wait for the mark it then writes: whether
it wrote it. -/
private def calms (name : String) (file : String → String) : IO Bool := do
  discard <| (IO.FS.removeFile (file "flood")).toBaseIO
  await s!"the flood of {name} to end" (System.FilePath.pathExists (file "over"))

/-- Wait for the attach of the session `name` to have made its terminal raw, the terminal whose
name a shell wrote to the file `path` (`tty`): whether it did. -/
private def awaitsRaw (name path : String) : IO Bool :=
  await s!"the attach of {name} to make its terminal raw" do
    let tty := (← readText path).trimAscii.toString
    if !tty.startsWith "/dev/" then
      return false
    let now ← IO.Process.output { cmd := "/bin/sh", args := #["-c", s!"stty -a < {tty}"] }
    return now.exitCode == 0 && has now.stdout "-icanon"

/-- A `/bin/sh` script that runs an attach to the session `name` on its terminal, standard error
there too, where the command line says how the attach ended. It writes the terminal's name to
`file "tty"` first and, once the attach ended, the terminal's settings before and after it and its
status to `file "done"`, each file by rename, so that one that exists is complete; it then keeps
the terminal open, so that what the attach wrote there stays to be read. `beside` is what it runs
before the attach, a job beside it. -/
private def attachScript (e : Env) (name : String) (file : String → String) (beside : String) :
    String :=
  s!"tty > {file "tty"}.tmp && mv {file "tty"}.tmp {file "tty"}; before=$(stty -g); {beside}\
     {e.bin} attach {name}; rc=$?; after=$(stty -g); \
     printf '%s\\n%s\\n%s\\n' \"$before\" \"$after\" \"$rc\" > {file "done"}.tmp && \
     mv {file "done"}.tmp {file "done"}; sleep 600"

/-- Run `attachScript` for the session `name` on a terminal of `cols` by `rows` of its own, whose
other end the caller reads, or does not, and retires (`Client.bye`). -/
private def attachOn (e : Env) (name : String) (file : String → String) (cols rows : UInt32)
    (beside : String := "") : IO Verify.Harness.Client := do
  let script := attachScript e name file beside
  let (pid, fd) ←
    launch (spawnPtyGuarded cols rows e.home "sh" #["-c", script] (env := some (← e.ptyEnvWith)))
  return { pid, fd }

/-- Whether `said`, what the shell that ran an attach wrote to its file (`attachScript`), says that
its terminal's settings were after the attach as before it and that the attach's status was
`status`. -/
private def handedBack (said : String) (status : Nat) : Bool :=
  match said.trimAscii.toString.splitOn "\n" with
  | [before, after, rc] =>
    !before.isEmpty && withoutPendin before == withoutPendin after && rc == toString status
  | _ => false

/-- How many bytes a terminal that is read slowly gives up at once (`sips`). -/
private def sipBytes : Nat := 2560

/-- How long a terminal that is read slowly gives up nothing after each read, in milliseconds
(`sips`): with `sipBytes`, 10 KiB a second at most. -/
private def sipMs : Nat := 250

/-- Read the terminal of `client` as one that is alive and slow gives it up: nothing for `quiet`
ms, then at most `sipBytes` bytes every `sipMs`, onto `took`, until `ready` holds of all that
`took` holds or the terminal ended, or until the hang guard has passed since the first read was
due, a hang of the wait for `what` (`hung`): whether `ready` held. Load only makes it slower. -/
private def sips (client : Verify.Harness.Client) (took : IO.Ref ByteArray) (quiet : Nat)
    (ready : ByteArray → Bool) (what : String) : IO Bool := do
  let deadline := (← Os.Shell.monotonicMs) + quiet + hangMs
  let mut pause := quiet
  while !ready (← took.get) do
    if deadline ≤ (← Os.Shell.monotonicMs) then
      hung what
      return false
    IO.sleep pause.toUInt32
    pause := sipMs
    let found ← Os.Shell.poll #[client.fd] #[Os.Shell.POLLIN] 0
    if found[0]! &&& (Os.Shell.POLLIN ||| Os.Shell.POLLHUP ||| Os.Shell.POLLERR) != 0 then
      let some bytes ← Os.Shell.read client.fd (USize.ofNat sipBytes) | return ready (← took.get)
      took.modify (· ++ bytes)
  return true

/-- Where the handback `leave` begins in `took`, what a terminal took of an attach, where all of it
is there and `says` follows it: none where it is not. -/
private def handedAt (took : ByteArray) (leave : List UInt8) (says : String) : Option Nat :=
  (findBytes took leave).filter fun start =>
    hasText (took.extract (start + leave.length) took.size) says

/-- A paste into an attach of a session that takes nothing, its holder, which takes what is typed,
stopped (`takerOf`), past what the attach holds (`Attach.holdCap`): the attach reads its terminal no
further, so that the paste waits
in the terminal, and once a signal ends it, it gives its line its leaving, `Attach.leaveMs`, to
take what it holds, and no longer,
reads what its terminal still holds, says how many bytes of both the holder did not take
(`Linger.App.client.unsentSays`) and answers as a signal's end answers, so that no byte typed for
the session reaches the shell that ran the attach, which reads what its terminal holds once the
attach is gone. What it says is exact: once the holder runs again, the session's program, which
writes what it reads to a file, raw, has read every byte of the paste the attach's terminal took
but those it said the holder did not take. The shell writes what it found to a file of its own by
rename, so a file that exists is complete; a marker typed at another attach (`typesAndLeaves`), once
that one is gone and its paste read, ends what the program reads of it. With `slowly`, the holder
runs, and it is the program that reads nothing, until the session and the attach keep all they
keep of the paste (`Session.Hold.typeAhead`, `Attach.holdCap`); from the signal on it reads at most
65536 bytes every two seconds, so that the attach's line takes a little again and again and is never
silent for long: the attach leaves no later for it, still holding most of what it held, and says
so. -/
private def heldPasteChecks (e : Env) (cols rows : UInt32) (slowly : Bool) : IO Unit := do
  let name := if slowly then "slow-paste" else "held-paste"
  let file (kind : String) : String := s!"{e.dir}/{name}.{kind}"
  let gotPath := file "got"
  if slowly then
    for kind in ["idle", "slow"] do
      IO.FS.writeFile (file kind) ""
    discard <|
        e.cli
          #["start", name, "/bin/sh", "-c",
            s!"stty raw -echo; : > {gotPath}; {whileExists (file "idle")}; \
               while [ -e {file "slow"} ]; do dd bs=4096 count=16 2>/dev/null >> {gotPath}; \
               sleep 2; done; exec cat >> {gotPath}"]
  else
    e.typeIn name #[s!"stty raw -echo && exec cat > {gotPath}"]
  let ttyPath := s!"{e.dir}/{name}.tty"
  let pidPath := s!"{e.dir}/{name}.pid"
  let errPath := s!"{e.dir}/{name}.err"
  let leftPath := s!"{e.dir}/{name}.left"
  let script :=
    s!"tty > {ttyPath}.tmp && mv {ttyPath}.tmp {ttyPath}; \
       sh -c 'echo $$ > {pidPath}.tmp && mv {pidPath}.tmp {pidPath} && \
       exec {e.bin} attach {name}' 2>{errPath}; rc=$?; : > {file "ended"}; \
       stty -icanon -echo min 0 time 10; left=$(head -c 67108864 | wc -c); \
       printf '%s %s\\n' \"$rc\" $left > {leftPath}.tmp && mv {leftPath}.tmp {leftPath}"
  let held ← takerOf e name
  let (pid, fd) ←
    launch (spawnPtyGuarded cols rows e.home "sh" #["-c", script] (env := some (← e.ptyEnvWith)))
  let pty : Verify.Harness.Client := { pid, fd }
  -- what the session and the attach keep of a paste, at least, and what the attach says it held
  let kept := (if slowly then Session.Hold.typeAhead else 0) + Linger.Session.Attach.holdCap
  let least :=
    if slowly then Linger.Session.Attach.holdCap / 4
    else Linger.Session.Attach.holdCap - Linger.Session.Attach.readCap
  let paste := ByteArray.mk (Array.replicate (kept + 3 * Linger.Session.Attach.holdCap) 0x61)
  try
    let reading ←
      await s!"the program of {name} to read its terminal raw" (System.FilePath.pathExists gotPath)
    let attached ← e.awaitClients name 1
    let raw ← awaitsRaw name ttyPath
    unless slowly do
      unless ← held.signal Os.Shell.sigstop do
        throw (IO.userError s!"the daemon of '{name}' had ended before it could be stopped")
      unless ← await s!"the daemon of '{name}' to stop" (stopped held.pid) do
        throw (IO.userError s!"the daemon of '{name}' did not stop")
    let took ← pty.fill paste (hangMs / 2)
    let some client := (← readText pidPath).trimAscii.toString.toNat?.map (·.toUInt32)
      | throw (IO.userError s!"the attach of '{name}' wrote no pid")
    if slowly then
      discard <| (IO.FS.removeFile (file "idle")).toBaseIO
    let before ← pastedInto gotPath
    let since ← Os.Shell.monotonicMs
    let signalled ← e.signalOwn client 15
    let ended ←
      await s!"the attach of {name} to end" (ms := Linger.Session.Attach.leaveMs + hangMs)
          (System.FilePath.pathExists (file "ended"))
    let stayed := (← Os.Shell.monotonicMs) - since
    let meanwhile := (← pastedInto gotPath) - before
    let left ←
      if
          ←
            await s!"the shell that ran the attach of {name} to read what is left" (ms :=
                hangMs + Linger.Session.process.replyMs) (System.FilePath.pathExists leftPath) then
        pure (← readText leftPath).trimAscii.toString
      else
        pure ""
    let err ← readText errPath
    let told := toldUnsent name err
    -- the holder runs again and reads what the attach's line took, to its end, and then the
    -- marker, which the program reads after all of it
    let continued ←
      if slowly then
        pure (← (IO.FS.removeFile (file "slow")).toBaseIO).toOption.isSome
      else
        held.signal Os.Shell.sigcont
    let gone ← e.awaitClients name 0
    let read ←
      await s!"the program of {name} to read its paste"
          (return (← pastedInto gotPath) + told.getD 0 ≥ took)
    let typed ← typesAndLeaves e name "Z"
    let marked ←
      await s!"the program of {name} to read the marker" do
          return (← IO.FS.readBinFile gotPath).data.contains 0x5A
    let taken ← pastedInto gotPath
    let how := if slowly then "a little at a time" else "nothing"
    expect
        (reading && attached && raw && signalled && kept ≤ took && took < paste.size && ended &&
          Linger.Session.Attach.leaveMs ≤ stayed &&
          (0 < meanwhile) == slowly &&
          left == "143 0" &&
          told.any (fun n => least ≤ n) &&
          continued &&
          gone &&
          read &&
          typed &&
          marked &&
          some (took - taken) == told &&
          taken ≤ took)
        s!"an attach whose session takes {how} of what is typed holds a paste back past its hold, \
          and a signal's end gives its line its leaving and no longer, reads what its terminal \
          holds and says exactly how much was not taken, so \
          that the shell that ran it reads none and the program all the rest (took {took} of \
          {paste.size}, ended after {stayed} ms, the program having read {meanwhile} meanwhile \
          and {taken} in all, rc and left {left.quote}, said {err.trimAscii.toString.quote})"
  finally
    for kind in ["idle", "slow"] do
      discard <| (IO.FS.removeFile (file kind)).toBaseIO
    discard <| held.signal Os.Shell.sigcont
    pty.bye (sendDetach := false)
    e.killAll #[name]
    held.close

/-- The peak resident set of the process `pid`, in KiB, as the harness reads a daemon's
(`Env.daemonPeakKb`): `VmHWM` of its `/proc` status, none on a host without `/proc`, and an error
where its status has no such line. -/
private def peakKb (pid : UInt32) : IO (Option Nat) := do
  unless ← System.FilePath.pathExists "/proc/self/status" do
    return none
  let status ← IO.FS.readFile s!"/proc/{pid}/status"
  match
    (procField status "VmHWM").bind fun value => (value.splitOn " ").head?.bind String.toNat? with
  | some kb =>
    return some kb
  | none =>
    throw (IO.userError s!"no VmHWM line for the process {pid}")

/-- Give `screen`, a terminal, what the terminal of `client` holds for its reader now, without
waiting for more. -/
private def readInto (client : Verify.Harness.Client) (screen : IO.Ref Vt) : IO Unit := do
  repeat
    let found ← Os.Shell.poll #[client.fd] #[Os.Shell.POLLIN] 0
    if found[0]! &&& Os.Shell.POLLIN == 0 then
      break
    let some bytes ← Os.Shell.read client.fd 65536 | break
    if bytes.isEmpty then
      break
    screen.modify (·.feed bytes.toList)

/-- An attach whose terminal takes nothing, the check reading none of it, while its session's
program floods it (`flooding`, `stalls`). What is typed at it reaches the program all the same, in
less than half the time an attach gives its terminal as it ends (`Attach.leaveMs`), where alone it
waits for it. It holds no more as the flood goes on: while the program writes twice as much again,
its peak resident set (`peakKb`) grows by less than twice what it holds of what the session shows,
what its terminal has yet to take and a read more (`Attach.showCap`, `Attach.readCap`), where a host
shows it. And once the flood has ended with a mark and the terminal is read again, it comes to show
what the session shows, the mark on it, as the worker's repaint of what it did not keep for the
client leaves it. -/
private def stalledChecks (e : Env) (cols rows : UInt32) : IO Unit := do
  let name := "stalled"
  let file (kind : String) : String := s!"{e.dir}/{name}.{kind}"
  let mark := "flood-over"
  let typed := "typed-at-a-stall"
  let started ← floods e name file mark s!"exec cat > {file "got"}"
  let client ← e.spawn #["attach", name] cols rows
  try
    let reading ←
      await s!"the program of {name} to read its terminal raw"
          (System.FilePath.pathExists (file "got"))
    let attached ← e.awaitClients name 1
    let stalled ← stalls name file
    let since ← Os.Shell.monotonicMs
    client.type typed
    let read ←
      await s!"the program of {name} to read what is typed at a terminal that takes nothing" do
          return has (← readText (file "got")) typed
    let after := (← Os.Shell.monotonicMs) - since
    expect
        (started && reading && attached && stalled && read &&
          after < Linger.Session.Attach.leaveMs / 2)
        s!"what is typed at an attach whose terminal takes nothing of its program's flood reaches \
          the program, in less than half a leaving ({after} ms after it was typed)"
    let before ← peakKb client.pid
    let runs ← floodRuns file
    let more ←
      await s!"the program of {name} to write twice as much again" do
          return runs + 2 * stallRuns outbufCap ≤ (← floodRuns file)
    let peak ← peakKb client.pid
    let holds := Linger.Session.Attach.showCap + Linger.Session.Attach.readCap
    expectMeasured (before.isSome && peak.isSome)
        (stalled && more && (peak.getD 0 - before.getD 0) * 1024 < 2 * holds)
        s!"an attach whose terminal takes nothing holds no more as its program's flood goes on \
          (its peak resident set {before.getD 0} kB, and {peak.getD 0} kB after \
          {2 * stallRuns outbufCap * floodRun} bytes more)"
    let over ← calms name file
    let marked ← e.awaitCapture name mark
    let model ← e.out #["capture", name]
    let screen ← IO.mkRef (Vt.init cols.toNat rows.toNat)
    let text : IO String := do
      return (String.fromUTF8? (ByteArray.mk (Render.screenText (← screen.get)).toArray)).getD ""
    let same ←
      await s!"the terminal of the attach of {name}, read again, to show what the session shows" do
          readInto client screen
          return (← text) == model
    let shown ← text
    expect (over && marked && has model mark && same) <|
        s!"the terminal of an attach that reads again, having taken nothing of a flood, comes to \
          show what the session shows, the mark its program wrote after the flood on it" ++
          if same then "" else s!" (the session's {model.quote}, the terminal's {shown.quote})"
  finally
    endFlood file
    client.bye
    e.killAll #[name]

/-- The detach key at an attach whose terminal takes nothing of its session's flood (`flooding`,
`stalls`), the check reading none of it, standard error, where the command line says how the attach
ended, on that terminal too: the attach detaches, drops what its terminal had yet to take and ends
once the time it gives the terminal to take the handback has passed (`Attach.leaveMs`), and before
twice that, what it says after going by the same time; and the terminal's settings are as the
attach found them, which a terminal has to take nothing for (`attachScript`, `handedBack`). -/
private def stalledDetachChecks (e : Env) (cols rows : UInt32) : IO Unit := do
  let name := "stalled-detach"
  let file (kind : String) : String := s!"{e.dir}/{name}.{kind}"
  let started ← floods e name file "flood-over" s!"exec cat > {file "got"}"
  let pty ← attachOn e name file cols rows
  try
    let attached ← e.awaitClients name 1
    let raw ← awaitsRaw name (file "tty")
    let flooded ← (· && ·) <$> stalls name file <*> calms name file
    let since ← Os.Shell.monotonicMs
    pty.detach
    let ended ←
      await s!"the attach of {name} to end" (ms := Linger.Session.Attach.leaveMs + hangMs)
          (System.FilePath.pathExists (file "done"))
    let stayed := (← Os.Shell.monotonicMs) - since
    let said := (← readText (file "done")).trimAscii.toString
    expect
        (started && attached && raw && flooded && ended && Linger.Session.Attach.leaveMs ≤ stayed &&
          stayed < 2 * Linger.Session.Attach.leaveMs &&
          handedBack said 0)
        s!"the detach key at an attach whose terminal takes nothing of its program's flood \
          detaches it: it ends once the time it gives its terminal to take the handback has \
          passed, and before twice that, 0, its terminal's settings as it found them (ended after \
          {stayed} ms, settings and status {said.quote})"
  finally
    endFlood file
    pty.bye (sendDetach := false)
    e.killAll #[name]

/-- The detach key at an attach whose terminal took nothing of its session's flood (`flooding`,
`stalls`), the check reading none of it, and is then read slowly (`sips`), from a fifth of the time
the attach gives it to take the handback (`Attach.leaveMs`) after the key. The attach drops what
its terminal had yet to take, so that the handback comes after what the terminal itself held, less
than a read's worth (`Attach.readCap`), and whole, each byte of it, after CAN, since what the
terminal took ends wherever the flood was cut; then the command line says there how the attach
ended, and of bytes not sent nothing; and the terminal's settings are as the attach found them and
its status 0 (`attachScript`, `handedBack`).

With `typed`, the session's holder, which takes what is typed, is stopped (`takerOf`), and the
attach holds most of a paste, more than a line takes and less than the attach holds
(`Attach.holdCap`), as the key comes: it stays for its line to take the paste, its leaving long,
and writes its terminal nothing more of the flood meanwhile, though the terminal is read by then, so
that the handback still comes after less than a read's worth; and after the handback it says how
many bytes of the paste were not sent, and then how it ended. -/
private def slowLeaveChecks (e : Env) (cols rows : UInt32) (typed : Bool) : IO Unit := do
  let name := if typed then "slow-unsent" else "slow-detach"
  let file (kind : String) : String := s!"{e.dir}/{name}.{kind}"
  let started ← floods e name file "flood-over" s!"exec cat > {file "got"}"
  let held ← takerOf e name
  let pty ← attachOn e name file cols rows
  let paste :=
    ByteArray.mk
      (Array.replicate (Linger.Session.Attach.holdCap - Linger.Session.Attach.readCap) 0x61)
  try
    let attached ← e.awaitClients name 1
    let raw ← awaitsRaw name (file "tty")
    let flooded ← (· && ·) <$> stalls name file <*> calms name file
    let pasted ←
      if typed then
        unless ← held.signal Os.Shell.sigstop do
          throw (IO.userError s!"the daemon of '{name}' had ended before it could be stopped")
        unless ← await s!"the daemon of '{name}' to stop" (stopped held.pid) do
          throw (IO.userError s!"the daemon of '{name}' did not stop")
        pty.put paste s!"the attach of {name} to take a paste"
      else
        pure true
    pty.detach
    let leave := Render.leaveFrom false cols.toNat
    let says := Linger.App.Api.endSays name .left
    let took ← IO.mkRef ByteArray.empty
    let read ←
      sips pty took (Linger.Session.Attach.leaveMs / 5)
          (fun bytes => (handedAt bytes leave says).isSome)
          s!"the terminal of the attach of {name}, read slowly, to be handed back"
    let ended ← awaitPath (file "done")
    let said := (← readText (file "done")).trimAscii.toString
    let bytes ← took.get
    let before := handedAt bytes leave says
    let after :=
      (String.fromUTF8? (bytes.extract (before.getD 0 + leave.length) bytes.size)).getD ""
    let told := toldUnsent name after
    let unsent :=
      if typed then told.any fun count => 0 < count && count ≤ paste.size else told.isNone
    expect
        (started && attached && raw && flooded && pasted && read && ended &&
          before.any (· < Linger.Session.Attach.readCap) &&
          unsent &&
          handedBack said 0)
        (s!"the detach key at an attach whose terminal took nothing of its program's flood and is \
            then read slowly" ++
          (if typed then ", while it holds a paste that its line does not take," else "") ++
          s!" drops what the terminal had yet to take and hands it back whole, after CAN, then \
            says how it ended" ++
          (if typed then " and, before that, how many bytes were not sent" else "") ++
          s!", 0, the terminal's settings as it found them (the handback after \
            {idxStr before} bytes of {bytes.size}, then {after.trimAscii.toString.quote}; settings \
            and status {said.quote})")
  finally
    endFlood file
    discard <| held.signal Os.Shell.sigcont
    pty.bye (sendDetach := false)
    e.killAll #[name]
    held.close

/-- The end of a session at an attach whose terminal took nothing of the last its program wrote,
lines of numbers and then a mark, the check reading none of it: less than an attach holds before it
reads its session no further (`Attach.showCap`), so that it hears the end, and more than a terminal
holds unread, so that it holds the mark. Read at once, the terminal is shown all of it, the mark
before the handback, which comes with no CAN before it, nothing having been dropped and the mark
ending between sequences; then the command line says how the session ended; and the terminal's
settings are as the attach found them and its status the program's (`attachScript`, `handedBack`).

With `late`, the terminal is read only from a moment before the attach's leaving is late (four
fifths of `Attach.leaveMs` after the session ended), and slowly (`sips`), so that the leaving is
late with some of the lines yet to be taken: the terminal is handed back whole all the same, in
time of the handback's own, and then told how the session ended. -/
private def endChecks (e : Env) (cols rows : UInt32) (late : Bool) : IO Unit := do
  let name := if late then "end-late" else "end-shown"
  let file (kind : String) : String := s!"{e.dir}/{name}.{kind}"
  let mark := "last-words"
  let lines := if late then 9000 else 6000
  IO.FS.writeFile (file "hold") ""
  let (startRc, _, _) ←
    e.cli
        #["start", name, "/bin/sh", "-c",
          s!"stty raw -echo; {whileExists (file "hold")}; seq 1 {lines}; \
             printf '\\r\\n{mark}\\r\\n'"]
  let pty ← attachOn e name file cols rows
  try
    let attached ← e.awaitClients name 1
    let raw ← awaitsRaw name (file "tty")
    discard <| (IO.FS.removeFile (file "hold")).toBaseIO
    let (status, _, _) ← e.cli #["wait", name]
    let leave := leaveAnsi cols.toNat
    let says := Linger.App.Api.endSays name (.ended (.program (.exited 0)))
    let handed (bytes : ByteArray) : Bool := (handedAt bytes leave says).isSome
    let took ← IO.mkRef ByteArray.empty
    let read ←
      if late then
        sips pty took (Linger.Session.Attach.leaveMs * 4 / 5) handed
            s!"the terminal of the attach of {name}, read slowly, to be handed back"
      else
        pty.awaitText took handed (what :=
            s!"the terminal of the attach of {name} to be handed back")
    let ended ← awaitPath (file "done")
    let said := (← readText (file "done")).trimAscii.toString
    let bytes ← took.get
    let before := handedAt bytes leave says
    -- what the terminal took before the handback: all the program wrote, and no CAN after it
    let shown :=
      before.any fun start =>
        hasText (bytes.extract 0 start) mark && (bytes.extract (start - 1) start).toList != [0x18]
    expect
        (startRc == 0 && attached && raw && status == 0 && read && ended && before.isSome &&
          (late || shown) &&
          handedBack said 0)
        (if late then
          s!"an attach whose session ended, its terminal read slowly and only from a moment \
            before its leaving is late, hands the terminal back whole all the same, in time of \
            the handback's own, then says how the session ended, 0, the terminal's settings as it \
            found them (the handback after {idxStr before} bytes of {bytes.size}; settings and \
            status {said.quote})"
        else
          s!"an attach whose session ended while its terminal took nothing shows the last of \
            what its program wrote once the terminal is read, then hands it back, with no CAN, \
            and says how the session ended, 0, the terminal's settings as it found them (the \
            handback after {idxStr before} bytes of {bytes.size}; settings and status \
            {said.quote})")
  finally
    discard <| (IO.FS.removeFile (file "hold")).toBaseIO
    pty.bye (sendDetach := false)
    e.killAll #[name]

/-- How many times the check of a terminal that another process writes reads a little of it
(`sharedChecks`). -/
private def sharedRounds : Nat := 32

/-- An attach whose terminal another process writes too, in a loop, a job of the shell that ran the
attach, while its session's program floods it (`flooding`, `stalls`) and the check reads nothing of
it: the writer waits in a write to the terminal, which no other write there passes, so that a
write of the attach's that waited for the terminal would wait for the writer as well. What is typed
reaches the program all the same. The terminal is then read a few KiB at a time, `sharedRounds`
times, so that the writer and the attach both find room there again and again, and each mark typed
after a read reaches the program before the next read. And the detach key ends the attach, the
terminal read on a little at a time, in less than twice the time it gives the terminal to take the
handback (`Attach.leaveMs`), 0, the terminal's settings as it found them (`attachScript`,
`handedBack`). The writer adds a line to a file for each it wrote to the terminal, which is
some once the terminal was read. -/
private def sharedChecks (e : Env) (cols rows : UInt32) : IO Unit := do
  let name := "shared"
  let file (kind : String) : String := s!"{e.dir}/{name}.{kind}"
  let started ← floods e name file "flood-over" s!"exec cat > {file "got"}"
  for kind in ["wait", "loop"] do
    IO.FS.writeFile (file kind) ""
  let writer :=
    s!"({whileExists (file "wait")}; : > {file "writing"}; \
       while [ -e {file "loop"} ] && printf '%0512d\\n' 0; do echo >> {file "lines"}; done) & "
  let pty ← attachOn e name file cols rows writer
  let reaches (typed : String) : IO Bool := do
    pty.type typed
    await s!"the program of {name} to read {typed.quote}, typed where another process writes" do
        return has (← readText (file "got")) typed
  try
    let attached ← e.awaitClients name 1
    let raw ← awaitsRaw name (file "tty")
    let flooded ← stalls name file
    discard <| (IO.FS.removeFile (file "wait")).toBaseIO
    let writing ← awaitPath (file "writing")
    let unread ← reaches "typed-unread;"
    let mut marked := 0
    for round in [0:sharedRounds] do
      let found ← Os.Shell.poll #[pty.fd] #[Os.Shell.POLLIN] 0
      if found[0]! &&& Os.Shell.POLLIN != 0 then
        discard <| Os.Shell.read pty.fd 4096
      unless ← reaches s!"mark-{round};" do
        break
      marked := marked + 1
    let written : IO Nat := return (← readText (file "lines")).length
    let shared ←
      await s!"the other writer of the terminal of {name} to write a line there" do
          return 0 < (← written)
    let wrote ← written
    expect
        (started && attached && raw && flooded && writing && unread && marked == sharedRounds &&
          shared)
        s!"what is typed at an attach whose terminal another process writes in a loop reaches \
          the program, while nobody reads the terminal and after each of {sharedRounds} reads of \
          a few KiB ({marked} marks read, the writer having written {wrote} lines)"
    let since ← Os.Shell.monotonicMs
    pty.detach
    let ended ←
      await s!"the attach of {name} to end" (ms := Linger.Session.Attach.leaveMs + hangMs) do
          let found ← Os.Shell.poll #[pty.fd] #[Os.Shell.POLLIN] 0
          if found[0]! &&& Os.Shell.POLLIN != 0 then
            discard <| Os.Shell.read pty.fd 4096
          System.FilePath.pathExists (file "done")
    let stayed := (← Os.Shell.monotonicMs) - since
    let said := (← readText (file "done")).trimAscii.toString
    expect (ended && stayed < 2 * Linger.Session.Attach.leaveMs && handedBack said 0)
        s!"the detach key ends an attach whose terminal another process writes in a loop, 0, the \
          terminal's settings as it found them (ended after {stayed} ms, settings and status \
          {said.quote})"
  finally
    endFlood file
    for kind in ["wait", "loop"] do
      discard <| (IO.FS.removeFile (file kind)).toBaseIO
    pty.bye (sendDetach := false)
    e.killAll #[name]

/-- `size` bytes that a terminal in raw mode passes on as they are, in an order that shows one lost
or moved. -/
private def ordered (size : Nat) : ByteArray :=
  ByteArray.mk ((Array.range size).map fun i => UInt8.ofNat (0x21 + i % 89))

/-- A paste, at an attach whose terminal takes nothing of its session's flood (`flooding`,
`stalls`), the check reading none of it, into a program that reads nothing, of more than the
session's holder and the attach keep of it (`Session.Hold.typeAhead`, `Attach.holdCap`): the attach
takes what both keep and reads its terminal no further, and once the program reads, it reads all of
the paste, in order. -/
private def stalledPasteChecks (e : Env) (cols rows : UInt32) : IO Unit := do
  let name := "stalled-paste"
  let file (kind : String) : String := s!"{e.dir}/{name}.{kind}"
  IO.FS.writeFile (file "idle") ""
  let started ←
    floods e name file "flood-over" s!"{whileExists (file "idle")}; exec cat > {file "got"}"
  let client ← e.spawn #["attach", name] cols rows
  let paste := ordered (Session.Hold.typeAhead + 3 * Linger.Session.Attach.holdCap)
  try
    let ready ← awaitPath (file "ready")
    let attached ← e.awaitClients name 1
    let flooded ← (· && ·) <$> stalls name file <*> calms name file
    let took ← IO.mkRef 0
    let kept ←
      await s!"the attach of {name} to take what its session and it keep of a paste" do
          let before ← took.get
          let more ← client.fill (paste.extract before paste.size) 1000
          took.set (before + more)
          return Session.Hold.typeAhead + Linger.Session.Attach.holdCap ≤ before + more
    let held ← took.get
    discard <| (IO.FS.removeFile (file "idle")).toBaseIO
    let rest ←
      if kept then
        client.put (paste.extract held paste.size) s!"the attach of {name} to take the rest"
      else
        pure false
    let read ←
      if rest then
        await s!"the program of {name} to read all of it" do
            return (← (System.FilePath.metadata (file "got")).toBaseIO).toOption.any
                (·.byteSize.toNat ≥ paste.size)
      else
        pure false
    let got ←
      if read then
        IO.FS.readBinFile (file "got")
      else
        pure ByteArray.empty
    expect
        (started && ready && attached && flooded && kept && held < paste.size && rest && read &&
          got == paste)
        s!"an attach whose terminal takes nothing of its program's flood takes a paste for a \
          program that reads nothing until its session and it keep {held} of {paste.size} bytes, \
          and the program reads all of them once it reads, in order (read {got.size}, the same: \
          {got == paste})"
  finally
    endFlood file
    discard <| (IO.FS.removeFile (file "idle")).toBaseIO
    client.bye (sendDetach := false)
    e.killAll #[name]

/-- An attach whose process can start no thread once its terminal is raw, as a limit of processes
(RLIMIT_NPROC) below what the user runs leaves it, starts none: its sampler's thread started before
its terminal was raw, so that it lives on, answers the detach key, exits 0 and hands its terminal
back as it found it, through tcsetattr(3), which starts neither a process nor a thread. Linux's
`prlimit` sets the limit of the running attach; a host without it measures no limit and skips the
check where the rest holds. The shell writes how the attach ended to a file of its own by rename,
so a file that exists is complete. -/
private def threadlessChecks (e : Env) (cols rows : UInt32) : IO Unit := do
  let prlimit := "/usr/bin/prlimit"
  let limits ← System.FilePath.pathExists prlimit
  let name := "threadless"
  e.typeIn name #["sleep 600"]
  let ttyPath := s!"{e.dir}/{name}.tty"
  let pidPath := s!"{e.dir}/{name}.pid"
  let donePath := s!"{e.dir}/{name}.done"
  let script :=
    s!"tty > {ttyPath}.tmp && mv {ttyPath}.tmp {ttyPath}; before=$(stty -g); \
       sh -c 'echo $$ > {pidPath}.tmp && mv {pidPath}.tmp {pidPath} && \
       exec {e.bin} attach {name}' 2>/dev/null; rc=$?; after=$(stty -g); \
       if [ \"$before\" = \"$after\" ]; then kept=same; else kept=changed; fi; \
       printf '%s %s\\n' \"$rc\" \"$kept\" > {donePath}.tmp && mv {donePath}.tmp {donePath}; \
       sleep 600"
  let (pid, fd) ←
    launch (spawnPtyGuarded cols rows e.home "sh" #["-c", script] (env := some (← e.ptyEnvWith)))
  let pty : Verify.Harness.Client := { pid, fd }
  try
    let attached ← e.awaitClients name 1
    let raw ←
      await s!"the attach of {name} to make its terminal raw" do
          let tty := (← readText ttyPath).trimAscii.toString
          if !tty.startsWith "/dev/" then
            return false
          let now ← IO.Process.output { cmd := "/bin/sh", args := #["-c", s!"stty -a < {tty}"] }
          return now.exitCode == 0 && has now.stdout "-icanon"
    let some client := (← readText pidPath).trimAscii.toString.toNat?
      | throw (IO.userError s!"the attach of '{name}' wrote no pid")
    let limited ←
      if limits then
        let out ←
          IO.Process.output { cmd := prlimit, args := #["--pid", toString client, "--nproc=1:1"] }
        pure (out.exitCode == 0)
      else
        pure true
    -- a window in which the attach must not end: it asks its sampler for a sample every second,
    -- and an attach that started a thread for each, under the limit, would have ended in it
    let lived := !(← waitFor 3000 (System.FilePath.pathExists donePath))
    let alive := lived && (← e.info name "clients") == some "1"
    pty.detach
    let said ←
      if
          ←
            await s!"the shell that ran the attach of {name} to say how it ended"
                (System.FilePath.pathExists donePath) then
        pure (← readText donePath).trimAscii.toString
      else
        pure ""
    expectMeasured limits (attached && raw && limited && alive && said == "0 same")
        s!"an attach that can start no thread once its terminal is raw lives on, detaches and \
          hands its terminal back as it found it (alive {alive}, said {said.quote})"
  finally
    pty.bye (sendDetach := false)
    e.killAll #[name]

/-- An attach that can start no thread for its transport, as under a limit of processes
(RLIMIT_NPROC) below what the user runs, answers that linger failed, 125 (`cli.noThread`), saying
why, and runs nothing: the attach of a remote session, whose transport a talk on pipes runs, once
it read its remotes file, a FIFO that holds the read until Linux's `prlimit` has set the attach's
limit (`heldRemotes`). A host without it measures no limit and skips the check (`expectMeasured`).
The shell writes how the attach ended to a file of its own by rename, so a file that exists is
complete. -/
private def threadlessRemoteChecks (e : Env) (cols rows : UInt32) : IO Unit := do
  let what :=
    "an attach that can start no thread for its transport answers that linger failed, saying \
      why, and runs nothing"
  unless ← System.FilePath.pathExists prlimitPath do
    expectMeasured false true what
    return
  let home := s!"{e.dir}/home"
  let (made, opened, ran, go, feed) ← heldRemotes e.dir home
  let pidPath := s!"{e.dir}/attach.pid"
  let errPath := s!"{e.dir}/attach.err"
  let donePath := s!"{e.dir}/attach.done"
  let script :=
    s!"sh -c 'echo $$ > {pidPath}.tmp && mv {pidPath}.tmp {pidPath} && \
       exec {e.bin} attach work@far' 2>{errPath}; rc=$?; \
       printf '%s\\n' \"$rc\" > {donePath}.tmp && mv {donePath}.tmp {donePath}; sleep 600"
  let (pid, fd) ←
    launch
        (spawnPtyGuarded cols rows home "sh" #["-c", script] (env :=
          some (← e.ptyEnvWith #[s!"HOME={home}"])))
  let pty : Verify.Harness.Client := { pid, fd }
  try
    let (reached, limits) ←
      try
        let reached ←
          await "the attach of work@far to open its remotes file"
              (System.FilePath.pathExists opened)
        let limits ←
          match (← readText pidPath).trimAscii.toString.toNat? with
          | some client =>
            if reached then
              lowerNproc client.toUInt32
            else
              pure none
          | none =>
            pure none
        pure (reached, limits)
      finally
        go.putStrLn "go"
        go.flush
    let said ←
      if
          ←
            await "the shell that ran the attach of work@far to say how it ended"
                (System.FilePath.pathExists donePath) then
        pure (← readText donePath).trimAscii.toString
      else
        pure ""
    let err ← readText errPath
    let fed ← waitOrKill feed hangMs
    let transported ← System.FilePath.pathExists ran
    let failed := Linger.App.cli.code (Linger.App.cli.answer Linger.App.cli.noThread)
    expect
        (made && reached && limits.isSome && said == toString failed &&
          has err "/bin/sh: no thread can start now" &&
          fed == some 0 &&
          !transported)
        s!"{what} (said {said.quote}, {err.trimAscii.toString.quote}, reached={reached}, \
          limited={limits.isSome}, fed={fed}, transported={transported})"
  finally
    pty.bye (sendDetach := false)
    reapOrKill feed 1000

/-- An empty chooser offers the default name and creates it only on an accepted Create. -/
private def chooserChecks (e : Env) (cols rows : UInt32) : IO Unit := do
  -- 8. An empty chooser offers the default name without creating it on entry.
  let defaults : Env := { e with dir := s!"{e.dir}/default" }
  let defaultName := Linger.Target.Name.defaultName
  let m ← defaults.spawnEnv #[s!"HOME={defaults.dir}"] #["attach"] cols rows
  try
    let screen ← IO.mkRef ByteArray.empty
    let offered ← m.awaitText screen (hasText · s!"+ Create {defaultName}")
    let absent := (← defaults.out #["ls", "--porcelain"]).isEmpty
    m.type "\r"
    let created ←
      await s!"ls to list {defaultName}" do
          return has (← defaults.out #["ls", "--porcelain"]) s!"\"name\":\"{defaultName}\""
    expect (offered && absent && created)
        "bare attach creates the default session only after accepting Create"
    let _ ← m.awaitFrame s!"the attach to {defaultName} to draw its first frame"
    m.detach
  finally
    m.bye (sendDetach := false)
    defaults.killAll #[defaultName]

/-- A detach, inside an unfinished image or a held title, and a signal that ends the client, hand
the terminal back (`Render.leaveFrom`), and a detach's handback keeps the client's own history, on
a client that moves its screen into its history at ED 2, as VTE does. -/
private def handbackChecks (e : Env) (cols rows : UInt32) (receiver : Vt) : IO Unit := do
  -- 9. detach hands the terminal back (`Render.leaveFrom`). A full-screen app's
  --    opening sequences are set from inside the session; after ctrl-\ the client
  --    must undo every one of them, or the user's shell is left on the alt screen
  --    with mouse reporting on, no cursor, a six-line scroll region and every
  --    ASCII character rendered as a box glyph. termios restores none of this.
  let h ← e.spawn #["attach", "hyg"] cols rows
  let _ ← e.awaitClients "hyg" 1
  h.type appStateCmd
  -- The unfinished image is the application's last output; once all of it has
  -- arrived the stream is quiet, so the handback below is the next thing read.
  let app ← IO.mkRef ByteArray.empty
  let _ ← h.awaitText app (hasText · openSixel)
  let dirty ← app.get
  -- non-vacuity for the checks below: the app state really got out to the
  -- client's terminal, so there is something to undo. These two needles are the
  -- APPLICATION's bytes — `modeSet`/`csiNum2` are used here only to spell two
  -- standard sequences, not as a tie to an emitter.
  expect (hasBytes dirty (modeSet 1049 true) && hasBytes dirty (csiNum2 5 10 0x72))
      "hygiene: the app state really reached the client terminal"
  let dirtyReceiver := receiver.feed dirty.toList
  expect
      (dirtyReceiver.inAlt && has dirtyReceiver.windowTitle "hostile-detach" &&
        !dirtyReceiver.atBoundary)
      "detach: the alternate-screen receiver holds a nonempty title before an unfinished image"
  h.detach
  -- the client exits once it has handed the terminal back, so this reads to its end of file
  let back ← drainToEnd h.fd "the detached client of hyg to end its output"
  let handedBack := dirtyReceiver.feed back.toList
  for (seqs, what) in leaveCases do
    expect (seqs.all (fun s => hasBytes back s)) ("detach " ++ what)
  expect (!handedBack.inAlt && handedBack.windowTitle.isEmpty && handedBack.atBoundary)
      "detach clears the title after neutralizing an unfinished image"
  -- CAN, then ST, then the whole constant verbatim. A program that died mid-DCS (a crashed
  -- sixel writer, as here) leaves the receiver's parser in a string state that would
  -- swallow this entire stream, exactly as it swallowed `restore` before cd7c17b; ST alone would
  -- end that string as the program meant it, here drawing the image it cut short, where CAN
  -- cancels it (ECMA-48 8.3.6). The comparison with `leaveFrom` is needed because the groups
  -- above can all be present in the wrong order or with bytes wedged between them, and
  -- `leave_canonical_all` proves the CONTENTS while no theorem can see that the client actually
  -- writes them.
  let leave := Render.leaveFrom dirtyReceiver.atBoundary cols.toNat
  expect (startsWithBytes back leave && back.toList.take 2 == [0x18, 0x1B])
      "detach inside an unfinished image leads with CAN, then ST, then the handback verbatim"
  -- and so no strict prefix of what the client writes changes the title, which only the
  -- handback's last byte clears (`leave_titles_last`)
  expect
      ((List.range leave.length).all fun k =>
        (dirtyReceiver.feed (back.toList.take k)).windowTitle == dirtyReceiver.windowTitle)
      "detach changes the title only with the handback's last byte"
  -- the handback keeps a client's own history, on a client that moves its screen into its
  -- history at ED 2, as VTE does; with ED 2 after its CAN (`Render.leaveCleared`) it would not.
  -- What the client writes after the handback, its notice on a line of its own, scrolls as any
  -- output does.
  let own := ownHistory cols rows
  let handedOwn := Vt.keeping Vt.vteKeeps vtePush Vt.feed own (back.toList.take leave.length)
  let clearedOwn :=
    Vt.keeping Vt.vteKeeps vtePush Vt.feed own
      (Render.leaveCleared dirtyReceiver.atBoundary cols.toNat)
  expect (!own.scrollback.isEmpty && handedOwn.scrollback == own.scrollback)
      s!"detach's handback keeps the client's own history ({own.scrollback.length} rows \
        before, {handedOwn.scrollback.length} after)"
  expect (clearedOwn.scrollback != own.scrollback)
      s!"detach's handback with ED 2 after its CAN moves the client's screen into its history \
        ({clearedOwn.scrollback.length} rows after)"
  h.bye (sendDetach := false)
  e.killAll #["hyg"]
  -- 9b. A signal that ends the client hands the terminal back as a detach does, and then the
  --    signal ends the client, as it ends a program that does not catch it, so its caller sees
  --    the signal itself, which a shell reports as 128 plus its number: SIGTERM, as a logout
  --    sends, SIGHUP, as a closed window sends, and SIGINT. Its session stays, with nobody
  --    attached.
  for (sig, what) in [((15 : UInt32), "SIGTERM"), (1, "SIGHUP"), (2, "SIGINT")] do
    let name := s!"sig{sig}"
    let c ← e.spawn #["attach", name] cols rows
    let shown ← IO.mkRef ByteArray.empty
    c.type s!"echo {name}-$((40+2))\r"
    let ready ← c.awaitText shown (hasText · s!"{name}-42")
    let mark := (← shown.get).size
    discard <| Os.Shell.signalChild c.pid sig
    let handed ← c.awaitText shown (hasBytes · (leaveAnsi cols.toNat)) (start := mark)
    let ended ← c.awaitEnding
    let left ← e.awaitClients name 0
    expect (ready && handed && ended == some (.signaled sig.toUInt8) && left)
        s!"{what} hands the terminal back and then ends the client ({repr ended})"
    c.bye (sendDetach := false)
    e.killAll #[name]
  -- 9c. A title longer than `oscCap` is held whole until it ends (`Scan.oscHeld`), so a client
  --    that detaches while the program is inside one was never inside it: it was never shown the
  --    title cut short, and it hands back at a boundary, without a CAN. The program ends the
  --    title once that client has gone, and the client attached then is shown it whole, so the
  --    daemon held it. No shell echoes into the title: the program begins it and ends it when
  --    the suite's files say, and writes nothing else.
  let heldTitle := "held-detach" ++ String.ofList (List.replicate Terminal.Mediation.oscCap 'x')
  let heldBegin := s!"{e.dir}/held-begin"
  let heldEnd := s!"{e.dir}/held-end"
  let gate (path : String) : String := s!"while [ ! -e {shellQuote path} ]; do sleep 0.1; done; "
  let (heldRc, _, _) ←
    e.cli
        #["start", "held", "/bin/sh", "-c",
          gate heldBegin ++ "printf 'held-mark\\033]2;" ++ heldTitle ++ "'; " ++ gate heldEnd ++
            "printf '\\007'; exec sleep 600"]
  let held ← e.spawn #["attach", "held"] cols rows
  let _ ← e.awaitClients "held" 1
  IO.FS.writeFile heldBegin ""
  let heldSeen ← IO.mkRef ByteArray.empty
  -- the client writes its own title after the mark, which a detach before it would drop, after CAN
  let marked ←
    held.awaitText heldSeen (titledAfter · "held-mark") (what :=
        "the client attached to held to show its last output and then its title")
  held.detach
  let heldBack ← drainToEnd held.fd "the detached client of held to end its output"
  let heldShown ← heldSeen.get
  let heldReceiver := receiver.feed heldShown.toList
  let heldHanded := heldReceiver.feed heldBack.toList
  expect (heldRc == 0 && marked && !hasText (heldShown ++ heldBack) "held-detach")
      "detach inside a held title: the client was never shown the title"
  -- the handback's bytes, not the first ones back: a title the client composes may come first
  let atBoundary :=
    heldReceiver.atBoundary && hasBytes heldBack (Render.leaveFrom true cols.toNat) &&
      !hasBytes heldBack [0x18] &&
      heldHanded.windowTitle.isEmpty &&
      heldHanded.atBoundary
  expect atBoundary <|
      "detach inside a held title hands back at a boundary, without a CAN" ++
        if atBoundary then ""
        else
          s!" (at a boundary {heldReceiver.atBoundary} and then {heldHanded.atBoundary}, title " ++
            s!"{heldHanded.windowTitle.quote}, the first bytes back {heldBack.toList.take 40})"
  held.bye (sendDetach := false)
  let again ← e.spawn #["attach", "held"] cols rows
  let _ ← e.awaitClients "held" 1
  IO.FS.writeFile heldEnd ""
  let againSeen ← IO.mkRef ByteArray.empty
  let whole ←
    again.awaitText againSeen (hasText · ("\x1b]2;" ++ heldTitle ++ "\x07")) (what :=
        "the client attached to held to be shown the title whole")
  let shownAgain ← againSeen.get
  expect whole <|
      "a held title, once it ends, is shown whole to the client attached" ++
        if whole then ""
        else
          s!" (the last bytes shown " ++
            s!"{(shownAgain.extract (shownAgain.size - 160) shownAgain.size).toList})"
  again.bye
  e.killAll #["held"]

/-- The screen a client's terminal shows once it has read `bytes`, from `receiver`, a blank terminal
of the session's size, as a capture writes the session's own (`Render.screenText`). -/
private def screenOf (receiver : Vt) (bytes : ByteArray) : String :=
  (String.fromUTF8? (ByteArray.mk (Render.screenText (receiver.feed bytes.toList)).toArray)).getD ""

/-- A client that attaches while the program streams a string to the clients attached, an image or
a clipboard's copy past `holdCap`, was never inside it: it is shown none of the rest of it and,
from its end, what every client is shown, so that its screen is the session's, while the client
attached before it is shown the string whole (`Scan.outside`). -/
private def joinChecks (e : Env) (cols rows : UInt32) (receiver : Vt) : IO Unit := do
  -- 9d. The program streams an image, a sixel of 4 KiB and more, and a clipboard's copy past
  --    `holdCap`, which the scanner passes byte by byte (`Scan.passes`). A second client attaches
  --    once the first has been shown the string's first part, and the program ends the string
  --    and prints a line when the suite's file says. The second client's screen is then the
  --    session's, which a capture shows, and the first was shown the string whole, to its end.
  let gate (path : String) : String := s!"while [ ! -e {shellQuote path} ]; do sleep 0.1; done; "
  let tildes := String.ofList (List.replicate 4096 '~')
  let copied := String.ofList (List.replicate 1000 'A')
  let cases : List (String × String × String × String × String × String) :=
    [("join-image", "an image", "printf '\\033Pq#0;2;0;0;0#0" ++ tildes ++ "#9'; ", "~#9",
        "printf '" ++ tildes ++ "\\033\\\\join-after'; ", "\x1b\\join-after"),
      ("join-copy", "a clipboard's copy past the hold's cap",
        "printf '\\033]52;c;'; i=0; while [ $i -lt 70 ]; do printf '%s' " ++ shellQuote copied ++
          "; i=$((i+1)); done; printf 'BCD'; ",
        "ABCD", "printf '%s' " ++ shellQuote copied ++ "; printf '\\007join-after'; ",
        "\x07join-after")]
  for (name, what, first, midway, rest, ending) in cases do
    let begin := s!"{e.dir}/{name}-begin"
    let more := s!"{e.dir}/{name}-more"
    let (rc, _, _) ←
      e.cli
          #["start", name, "/bin/sh", "-c",
            gate begin ++ first ++ gate more ++ rest ++ "exec sleep 600"]
    let inside ← e.spawn #["attach", name] cols rows
    let _ ← e.awaitClients name 1
    IO.FS.writeFile begin ""
    let insideSeen ← IO.mkRef ByteArray.empty
    let passing ←
      inside.awaitText insideSeen (hasText · midway) (what :=
          s!"the first client of {name} to be shown the string's first part")
    let joiner ← e.spawn #["attach", "--read-only", name] cols rows
    let joined ← e.awaitClients name 2
    IO.FS.writeFile more ""
    let joinerSeen ← IO.mkRef ByteArray.empty
    let after ←
      joiner.awaitText joinerSeen (hasText · "join-after") (what :=
          s!"the second client of {name} to be shown the line after the string")
    let ended ←
      inside.awaitText insideSeen (hasText · ending) (what :=
          s!"the first client of {name} to be shown the string's end")
    let model ← e.out #["capture", name]
    let joinerScreen := screenOf receiver (← joinerSeen.get)
    let insideScreen := screenOf receiver (← insideSeen.get)
    let same := joinerScreen == model
    expect (rc == 0 && passing && joined && after && same) <|
        s!"a client that attaches during {what} is shown none of the rest of it: its screen is \
          the session's" ++
          if same then "" else s!" (the session's {model.quote}, the client's {joinerScreen.quote})"
    expect (ended && insideScreen == model)
        s!"the client attached before {what} is shown it whole, to its end"
    joiner.bye
    inside.bye
    e.killAll #[name]

/-- A hand-back write that fails still restores the terminal's mode. -/
private def rawCleanupChecks (e : Env) (cols rows : UInt32) : IO Unit := do
  -- If the hand-back write fails, termios restoration must still run. stdout is a
  -- second terminal, so attach passes its tty check and enters raw mode; closing that
  -- terminal's only master while attached makes the hand-back write fail. The shells
  -- publish each file the check waits for by rename, so a file that exists is complete.
  e.typeIn "raw-cleanup" #["sleep", "600"]
  let text (path : String) : IO String := return (← readText path).trimAscii.toString
  let outTty := s!"{e.dir}/raw-cleanup.out-tty"
  let env ← e.ptyEnvWith
  let (outPid, outFd) ←
    launch
        (Os.Shell.spawnPty cols rows "" "sh"
          #["-c", s!"tty > {outTty}.tmp && mv {outTty}.tmp {outTty}; exec sleep 600"] (env :=
          some env))
  let _ ← await s!"{outTty} to name a terminal" (return (← text outTty).startsWith "/dev/")
  let rawTty := s!"{e.dir}/raw-cleanup.tty"
  let beforePath := s!"{e.dir}/raw-cleanup.before"
  let modesPath := s!"{e.dir}/raw-cleanup.modes"
  let cleanupScript :=
    s!"tty > {rawTty}; before=$(stty -g); \
       printf '%s\\n' \"$before\" > {beforePath}.tmp && mv {beforePath}.tmp {beforePath}; \
       {e.bin} attach raw-cleanup >{← text outTty} 2>/dev/null; rc=$?; after=$(stty -g); \
       printf '%s\\n%s\\n%s\\n' \"$before\" \"$after\" \"$rc\" > {modesPath}.tmp && \
       mv {modesPath}.tmp {modesPath}"
  let (rawPid, rawFd) ←
    launch (spawnPtyGuarded cols rows "" "sh" #["-c", cleanupScript] (env := some env))
  let rawProbe : Verify.Harness.Client := { pid := rawPid, fd := rawFd }
  -- attach registers before it enters raw mode, so wait for the mode itself. The tty
  -- path is written before `before`, and only a successful, nonempty read counts.
  let entered ←
    await "the attach of raw-cleanup to change its terminal's mode" do
        let before := withoutPendin (← text beforePath)
        if before.isEmpty then
          return false
        let now ←
          IO.Process.output { cmd := "/bin/sh", args := #["-c", s!"stty -g < {← text rawTty}"] }
        let mode := withoutPendin now.stdout.trimAscii.toString
        return now.exitCode == 0 && !mode.isEmpty && mode != before
  -- Closing the only master hangs up stdout; its sleep is reaped with it.
  ({ pid := outPid, fd := outFd } : Verify.Harness.Client).bye (sendDetach := false)
  rawProbe.detach
  let _ ← awaitPath modesPath
  expect
      (match (← text modesPath).splitOn "\n" with
      | [before, after, rc] =>
        entered && !before.isEmpty && withoutPendin before == withoutPendin after && rc != "0"
      | _ => false)
      "attach restores tty mode even when leaveAnsi cannot be written"
  rawProbe.bye (sendDetach := false)
  e.killAll #["raw-cleanup"]

/-- LINGER_NO_DETACH_KEY, set to any value, disables the detach key. -/
private def noDetachChecks (e : Env) (cols rows : UInt32) : IO Unit := do
  -- 10. LINGER_NO_DETACH_KEY, set to any value, empty included, disables the ctrl-\
  --     detach key (help promise, `detachEnabled_writable`, and the mirror of check 2).
  --     With the env var set, ctrl-\ is ordinary input: the client stays attached and
  --     the byte reaches the session's pty.
  for (value, name) in [("1", "nd"), ("", "nd-empty")] do
    let nd ← e.spawnEnv #[s!"LINGER_NO_DETACH_KEY={value}"] #["attach", name] cols rows
    let _ ← nd.awaitFrame s!"the attach to {name} to draw its first frame"
    -- the shell the attach started ignores the SIGQUIT the byte raises once it runs commands, as
    -- a person sees from its prompt before typing
    nd.type "echo nd-$((10+1))\r"
    let ready ← e.awaitCapture name "nd-11"
    nd.detach -- would detach if the key were enabled
    -- the client reads its input in order and drops what follows a detach key, so the line after
    -- the key reaching the session shows that the key was read and did not detach
    nd.type "echo nd-$((20+2))\r"
    -- a detach ends the attach, and no line follows it: either event ends the wait, so a detach
    -- is a wrong result at once, never a hang
    let settled ←
      await s!"a capture of {name} to show nd-22, or its attach to end" do
          return has (← e.out #["capture", "--history", name]) "nd-22" || (← hasEnded nd.pid)
    let reached := has (← e.out #["capture", "--history", name]) "nd-22"
    -- `-1` from WNOHANG waitpid is "still running"
    expect (ready && settled && reached && (← Os.Shell.waitpidNohang nd.pid) == -1)
        s!"LINGER_NO_DETACH_KEY={value}: ctrl-\\ does not detach (client still attached)"
    expect (has (← e.out #["ls"]) name) s!"LINGER_NO_DETACH_KEY={value}: session still live"
    expect reached s!"LINGER_NO_DETACH_KEY={value}: input still reaches the session"
    e.killAll #[name]
    nd.bye (sendDetach := false)

/-- A program's requests that a terminal report keys as escape sequences reach no client: xterm's
`modifyOtherKeys` at 2 (`CSI > 4 ; 2 m`), written short or padded past the 192 bytes the mediator
holds of a control sequence, and the kitty keyboard protocol's push and set of its flags
(`CSI > 1 u`, `CSI = 1 ; 1 u`), so that the client's terminal goes on sending Ctrl-\ as it did;
while a sequence the terminal acts on, padded so, reaches clients in its short spelling: bold,
SGR 1, as `CSI 1 m`. What reached the harness is read up to a line the program prints after
them. -/
private def keyRequestChecks (e : Env) (cols rows : UInt32) : IO Unit := do
  -- 10b. the requests are spelled for `printf` to interpret; the typed line holds no ESC, and
  --      the lines the program prints after them, kq-42 and kq-51, are not the line typed; `z`
  --      holds the padding, 200 zeros, which the terminal reads as a parameter's leading zeros
  let pad := String.ofList (List.replicate 200 '0')
  let requests :=
    ["\x1b[>4;2m", "\x1b[>1u", "\x1b[=1;1u", s!"\x1b[>{pad}4;2m"].map (·.toUTF8.toList)
  let c ← e.spawn #["attach", "kq"] cols rows
  let _ ← c.awaitFrame "the attach to kq to draw its first frame"
  let acc ← IO.mkRef ByteArray.empty
  c.type
      ("z=$(printf %0200d 0); printf '\\033[>4;2m\\033[>1u\\033[=1;1u\\033[>%s4;2mkq-%d\\n" ++
        "\\033[%s1mkq-%d\\033[m\\n' \"$z\" $((40+2)) \"$z\" $((50+1))\r")
  let shown ← c.awaitText acc (hasText · "kq-51") (what := "the client of kq to show kq-51")
  let got ← acc.get
  let reached := requests.filter (hasBytes got ·)
  expect (shown && hasText got "kq-42" && reached.isEmpty)
      s!"a program's requests to report keys as escape sequences, padded or not, reach no client \
        (reached: {reached})"
  expect (shown && hasText got "\x1b[1mkq-51")
      "a sequence the terminal acts on, padded past what the mediator holds of one, reaches \
        clients in its short spelling"
  c.bye
  e.killAll #["kq"]

/-- The detach key detaches in each form a terminal sends Ctrl-\ in, which the harness sends
unprompted, as a terminal does that reports keys so for another program, kitty with flags pushed
earlier or tmux with extended keys: xterm's `modifyOtherKeys` form,
`CSI 27 ; 5 ; 92 ~`, and the kitty keyboard protocol's, `CSI 92 ; 5 u`, pressed or repeated (`:1`,
`:2`). Its release (`:3`) ends no keystroke and detaches nothing, and `LINGER_NO_DETACH_KEY`
governs every form as it governs 0x1C. The session runs `cat` on a cooked terminal, so that each
form, read as input, is a line's text that `^U` erases. -/
private def detachFormChecks (e : Env) (cols rows : UInt32) : IO Unit := do
  -- 10c. after each form the harness types `^U` and a marker line: a detach drops what follows
  --      the key and ends the attach, while input reaches the session, whose capture then shows
  --      the marker, so either event ends the wait, never a hang
  let forms := ["\x1b[27;5;92~", "\x1b[92;5u", "\x1b[92;5:1u", "\x1b[92;5:2u"]
  let (startRc, _, _) ← e.cli #["start", "dk", "cat"]
  let shows (marker : String) : IO Bool := do
    return has (← e.out #["capture", "--history", "dk"]) marker
  let typeAt (c : Verify.Harness.Client) (keys marker : String) : IO (Bool × Bool) := do
    let _ ← c.awaitFrame "the attach to dk to draw its first frame"
    discard <| c.put (keys ++ "\x15" ++ marker ++ "\r").toUTF8 s!"the client to take {keys.quote}"
    let _ ←
      await s!"a capture of dk to show {marker}, or its attach to end" do
          return (← shows marker) || (← hasEnded c.pid)
    return (← shows marker, ← hasEnded c.pid)
  let mut detached : List String := []
  let mut index := 0
  for form in forms do
    index := index + 1
    let c ← e.spawn #["attach", "dk"] cols rows
    let (reached, ended) ← typeAt c form s!"dk-{index}"
    if ended && !reached then
      detached := form :: detached
    c.bye (sendDetach := !ended)
  let released ← e.spawn #["attach", "dk"] cols rows
  let (releaseReached, releaseEnded) ← typeAt released "\x1b[92;5:3u" "dk-release"
  released.bye (sendDetach := !releaseEnded)
  let kept ← e.spawnEnv #["LINGER_NO_DETACH_KEY=1"] #["attach", "dk"] cols rows
  let (keptReached, keptEnded) ← typeAt kept (String.join forms) "dk-kept"
  e.killAll #["dk"]
  kept.bye (sendDetach := false)
  expect
      (startRc == 0 && detached.length == forms.length && releaseReached && !releaseEnded &&
        keptReached &&
        !keptEnded)
      s!"Ctrl-\\ as CSI 27;5;92~ and as CSI 92;5u, pressed or repeated, detaches, its release \
        does not, and LINGER_NO_DETACH_KEY governs them (detached by \
        {detached.reverse.map (·.quote)}, release reached {releaseReached} and ended \
        {releaseEnded}, with the variable reached {keptReached} and ended {keptEnded})"

/-- The scrollback reaches the client's own scrollback, in one burst under the output caps: on a
client that moves its screen into its history at ED 2, as VTE does (`Vt.vteKeeps`), the client's
history ends as the session's, and the repaint erases the client's own with its main screen shown.
The same burst with ED 2 after the history's rows (`Render.historyCleared`) or with its ED 3 on the
alternate screen (`Render.altErased`) is told apart. -/
private def scrollbackChecks (e : Env) (cols rows : UInt32) : IO Unit := do
  -- 11. the scrollback reaches the client's own scrollback. `restore` paints the
  --     session's ring first and scrolls it off, so the reattach burst carries lines
  --     that are no longer on the screen at all — and the client's wheel-scroll,
  --     search and selection find them. The `ED 3` that stops a second attach
  --     stacking a second copy is emitted AFTER the clean slate, as ncurses
  --     `clear(1)` sends it after its `ED 2`, because `restoreBody` already clears
  --     before `screensAnsi`.
  let s1 ← e.spawn #["attach", "sb"] cols rows
  let _ ← s1.awaitFrame "the attach to sb to draw its first frame"
  s1.type "i=1; while [ $i -le 60 ]; do echo sbline-$i; i=$((i+1)); done\r"
  let _ ←
    await "a capture of sb to hold the line sbline-60"
        (return (lines (← e.out #["capture", "--history", "sb"])).contains "sbline-60")
  -- the client reads the output in order: its last line ends what came before
  let _ ← s1.awaitNeedle "sbline-60"
  -- exact-line membership, not substring: the typed line the tty echoed back
  -- contains `sbline-$i`, and only the shell's output lines are the markers
  -- themselves; `has` would weaken it.
  let histS := lines (← e.out #["capture", "--history", "sb"])
  expect
      (histS.contains "sbline-1" && !(histS.drop (histS.length - rows.toNat)).contains "sbline-1")
      "scrollback: the early lines are in the ring, off the 24-row screen"
  s1.detach
  let _ ← e.awaitClients "sb" 0
  s1.bye (sendDetach := false)
  let s2 ← e.spawn #["attach", "sb"] cols rows
  -- the reattach's repaint is one synchronized update, read until it closes
  let burstSeen ← IO.mkRef ByteArray.empty
  let _ ← s2.awaitText burstSeen (hasBytes · Render.syncEnd) (what := "the repaint of sb to close")
  let burst ← burstSeen.get
  expect ((findText burst "sbline-1").isSome)
      "scrollback: a line that scrolled off the screen is replayed on reattach"
  expect ((findText burst "sbline-60").isSome) "scrollback: the screen is still replayed too"
  -- `cleanAnsi` is `restoreBody`'s clean slate, ED 3 is `scrollbackAnsi`'s ring clear:
  -- the needles are those two emitters, so the check is about the ORDER of the
  -- implementation's own writes and not about two byte literals.
  let iSlate := findBytes burst Render.cleanAnsi
  let i3 := findBytes burst (csiNum 3 0x4A)
  let edOk :=
    match iSlate, i3 with
    | some a, some b => a < b
    | _, _ => false
  expect edOk
      s!"scrollback: ED 3 present and after the clean slate (slate at {idxStr iSlate}, 3J at \
      {idxStr i3})"
  -- the client's history ends as linger's terminal's, the session's lines and none of its own,
  -- on a client that moves its screen into its history at ED 2, as VTE does; with ED 2 after the
  -- history's rows it gains the blank screen they leave
  let own := ownHistory cols rows
  let mine := own.feed burst.toList
  let kept := Vt.keeping Vt.vteKeeps vtePush Vt.feed own burst.toList
  let cleared := Vt.keeping Vt.vteKeeps vtePush Vt.feed own (Render.historyCleared burst.toList)
  let inHistory := fun (u : Vt) (line : String) =>
    u.scrollback.any fun row => Render.rowText row == line.toUTF8.toList
  expect
      (inHistory own "own" && inHistory kept "sbline-1" && !inHistory kept "own" &&
        kept.scrollback == mine.scrollback)
      s!"scrollback: the client's history ends as the session's, on a client that moves its \
        screen into its history at ED 2 ({kept.scrollback.length} rows, \
        {mine.scrollback.length} in linger's terminal)"
  expect (cleared.scrollback != mine.scrollback)
      s!"scrollback: with ED 2 after the history's rows that client gains the screen they leave \
        ({cleared.scrollback.length} rows)"
  -- the repaint erases the client's history with its main screen shown, from a client on its
  -- alternate screen too, where VTE and tmux would erase the main screen's history and Ghostty
  -- and kitty none
  let altAt := Vt.altErases (fun u => (Vt.stick u).alt) Vt.feed (own.feed (modeSet 1049 true))
  expect (!altAt burst.toList)
      "scrollback: the repaint erases the client's history with its main screen shown"
  expect (altAt (Render.altErased burst.toList))
      "scrollback: the repaint with its ED 3 on the alternate screen is told apart"
  expect (burst.size < outputChunk)
      s!"scrollback: the reattach burst fits one outputChunk ({burst.size} bytes, \
      cap {outputChunk}; outbufCap is {outbufCap})"
  s2.type "echo alive-$((20+22))\r"
  let alive ← IO.mkRef ByteArray.empty
  expect (← s2.awaitText alive (hasText · "alive-42"))
      "scrollback: the client survives the burst and is still interactive"
  --     …and again with a ring of per-cell truecolour rows, which is the shape
  --     whose bytes the budget exists for: ~40 B per column instead of one.
  let tc := s!"{e.dir}/tc.sh"
  IO.FS.writeFile tc tcScript
  s2.type s!"sh {tc}\r"
  let truecolour ← IO.mkRef ByteArray.empty
  let _ ← s2.awaitText truecolour (hasText · "tcline-60")
  s2.detach
  let _ ← e.awaitClients "sb" 0
  s2.bye (sendDetach := false)
  let s3 ← e.spawn #["attach", "sb"] cols rows
  let burstTcSeen ← IO.mkRef ByteArray.empty
  let _ ←
    s3.awaitText burstTcSeen (hasBytes · Render.syncEnd) (what :=
        "the truecolour repaint of sb to close")
  let burstTc ← burstTcSeen.get
  expect ((findText burstTc "tcline-1").isSome)
      "scrollback: a truecolour line that scrolled off is replayed too"
  expect (burstTc.size < outbufCap)
      s!"scrollback: the truecolour burst stays under outbufCap \
      ({burstTc.size} bytes, cap {outbufCap})"
  s3.type "echo tc-alive-$((21+21))\r"
  let tcAlive ← IO.mkRef ByteArray.empty
  expect (← s3.awaitText tcAlive (hasText · "tc-alive-42"))
      "scrollback: the client survives the truecolour burst"
  s3.bye (sendDetach := false)

/-- A repaint of a session with no history keeps the client's own history, on a client that moves
its screen into its history at ED 2, as VTE does (`Vt.vteKeeps`): here linger's terminal, which
there scrolls its screen's rows into its history with line feeds from home, where the repaint's
prologue leaves the cursor. The same burst with its clean slate written as ED 2
(`Render.wholeErased`), as linger repainted before, moves that client's screen into its history,
so the check tells the two apart. -/
private def keptHistoryChecks (e : Env) (cols rows : UInt32) : IO Unit := do
  -- 11b. `cat` prints nothing, so the session's screen never scrolls and it has no history
  let (startRc, _, _) ← e.cli #["start", "kh", "cat"]
  let k ← e.spawn #["attach", "kh"] cols rows
  let seen ← IO.mkRef ByteArray.empty
  let _ ← k.awaitText seen (hasBytes · Render.syncEnd) (what := "the repaint of kh to close")
  let burst := (← seen.get).toList
  e.killAll #["kh"]
  k.bye (sendDetach := false)
  let own := ownHistory cols rows
  let kept := Vt.keeping Vt.vteKeeps vtePush Vt.feed own burst
  let erased := Vt.keeping Vt.vteKeeps vtePush Vt.feed own (Render.wholeErased burst)
  expect (startRc == 0 && !own.scrollback.isEmpty && kept.scrollback == own.scrollback)
      s!"attach: a repaint of a session with no history keeps the client's own \
        ({own.scrollback.length} rows of history before it, {kept.scrollback.length} after)"
  expect (erased.scrollback != own.scrollback)
      s!"attach: the repaint with its clean slate as ED 2 moves the client's screen into its \
        history ({erased.scrollback.length} rows after it)"

/-- Attach, detach, reattach, mirroring, waiting, hand-back and scrollback, a client's death, the
look again at a daemon that closes the attach before it lets it in, on a pty of `cols` by `rows`,
the attach suite's checks that wait out no program's work and no patience. -/
private def mainChecks (e : Env) (cols rows : UInt32) : IO Unit := do
  sigkillChecks
  closeChecks e
  focusChecks e
  unsizedChecks e
  unletChecks e
  let receiver := Vt.init cols.toNat rows.toNat
  -- The emitter supplies the expected default bytes; public VT observers check
  -- the terminal state reached by the actual output stream.
  let emptyTitle := titleAnsi receiver
  -- 1. attach creates a live shell. Assert on the EXPANSION, not the typed text:
  -- the tty echoes what was typed, so `marker-$((21+21))` would appear on screen
  -- even if nothing ran; only `marker-42` says the shell executed it.
  let c1 ← e.spawn #["attach", "demo"] cols rows
  let attached ← e.awaitClients "demo" 1
  c1.type "echo marker-$((21+21))\r"
  expect (← c1.awaitText (← IO.mkRef ByteArray.empty) (hasText · "marker-42"))
      "attach: command executes, output streams back"
  let unshown ← hugePagesUnshown
  let read (record : IO String) : IO String := do
    if unshown.isSome then
      return ""
    try
      record
    catch _ =>
      return ""
  let client := procField (← read (IO.FS.readFile s!"/proc/{c1.pid}/status")) "THP_enabled"
  let daemon := procField (← read (e.daemonRecord "demo" "status")) "THP_enabled"
  let held := procField (← read (e.daemonRecord "demo" "smaps_rollup")) "AnonHugePages"
  expectMeasured unshown.isNone (attached && (unshown.isSome || client == some "0"))
      s!"an attach client opts out of transparent huge pages: THP_enabled 0 in its /proc status \
        ({hugePagesSaid unshown s!"{client}"})"
  expectMeasured unshown.isNone
      (attached && (unshown.isSome || daemon == some "0" && held == some "0 kB"))
      s!"a session's daemon inherits the opt-out of transparent huge pages from the command that \
        started it, and holds none: THP_enabled 0, AnonHugePages 0 kB \
        ({hugePagesSaid unshown s!"{daemon}, {held}"})"
  -- 2. ctrl-\ detaches; the client exits but the session lives. WNOHANG waitpid
  -- sees the child gone (`Client.reap` returns the status; `-1` is "still running").
  c1.detach
  let st1 ← c1.awaitExit "the detached client of demo to exit"
  expect (st1 ≥ 0) "detach: client exited on ctrl-backslash"
  c1.bye (sendDetach := false) -- fd and any zombie only; the client already left
  expect (has (← e.out #["ls"]) "demo") "detach: session still listed"
  -- 3. background output while detached reaches the emulator: a session with zero
  -- clients still advances
  let _ ← e.cli #["send", "demo", "echo while-detached-$((40+2))\n"]
  expect (← e.awaitCapture "demo" "while-detached-42") "session advances while nobody attached"
  -- 4. reattach: restore shows the old screen contents
  let c2 ← e.spawn #["attach", "demo"] cols rows
  -- the repaint is one synchronized update, read until it closes
  let seen2 ← IO.mkRef ByteArray.empty
  let _ ← c2.awaitText seen2 (hasBytes · Render.syncEnd) (what := "the repaint of demo to close")
  let out2 ← seen2.get
  expect (hasText out2 "marker-42" && hasText out2 "while-detached-42")
      "reattach: restore replays prior screen"
  -- A client a program left in DEC Special Graphics, in G0 and G1 (`ESC ( 0`, `ESC ) 0`) with G1
  -- invoked as GL (SO), shows the repaint in ASCII, since the prologue designates ASCII in both
  -- and shifts G0 in before the paint (`Render.prologueAnsi`): one that kept those sets would show
  -- `marker-42` as `└▒⎼┐␊⎼-42`.
  let graphics := escCharset 0x28 0x30 ++ escCharset 0x29 0x30 ++ [0x0E]
  let drawn := ByteArray.mk (Render.screenText ((receiver.feed graphics).feed out2.toList)).toArray
  expect (hasText drawn "marker-42" && hasText drawn "while-detached-42")
      "reattach: a client a program left in DEC Special Graphics shows the replayed screen in ASCII"
  -- The repaint is one synchronized update: the first bytes the attaching client writes open
  -- it, and the history and the screen arrive before it closes.
  let synced :=
    match findBytes out2 Render.syncEnd with
    | some close =>
        let inside := out2.extract Render.syncBegin.length close
        out2.toList.take Render.syncBegin.length == Render.syncBegin &&
        !hasBytes inside Render.syncBegin &&
        hasText inside "marker-42" &&
        hasText inside "while-detached-42"
    | none => false
  expect synced "reattach: the repaint opens the client's output and is one synchronized update"
  shapeChecks e cols rows
  -- 5. two clients mirror output
  let c3 ← e.spawn #["attach", "demo"] cols rows
  let seen3 ← IO.mkRef ByteArray.empty
  let _ ←
    c3.awaitText seen3 (hasBytes · Render.syncEnd) (what := "the second repaint of demo to close")
  let out3 ← seen3.get
  c2.type "printf '\\033]2;hostile-exit\\007'; echo both-$((2+1))\r"
  -- the title precedes the echo in the stream, so it has arrived with `both-3`
  let mirror2 ← IO.mkRef ByteArray.empty
  let mirror3 ← IO.mkRef ByteArray.empty
  let _ ← c2.awaitText mirror2 (hasText · "both-3")
  let _ ← c3.awaitText mirror3 (hasText · "both-3")
  let o2 ← mirror2.get
  let o3 ← mirror3.get
  expect (hasText o2 "both-3" && hasText o3 "both-3") "two clients mirror the session"
  let receiver2 := (receiver.feed out2.toList).feed o2.toList
  let receiver3 := (receiver.feed out3.toList).feed o3.toList
  expect (has receiver2.windowTitle "hostile-exit" && has receiver3.windowTitle "hostile-exit")
      "shell exit: both receivers hold the application's nonempty title"
  -- 6. exit inside the shell ends the session and notifies clients, who saw it end, so
  -- nothing of it stays listed; its end record still answers `wait`
  c2.type "exit\r"
  -- Read both handbacks while the clients exit: Darwin discards a closed pty's unread
  -- output after about a second.
  let drain2 ← IO.asTask (drainUntilEnd c2.fd)
  let drain3 ← IO.asTask (drainUntilEnd c3.fd)
  expect
      (←
        await "demo to be listed no longer" do
            return (← e.field "demo" "status").isNone && (← e.info "demo" "pid").isNone &&
                !(← System.FilePath.pathExists s!"{e.dir}/demo.ckpt"))
      "shell exit in an attached session ends it, and nothing of it stays listed"
  let (seenRc, _, _) ← e.cli #["wait", "demo"]
  expect (seenRc == 0) s!"a seen ending's record still answers wait (rc={seenRc})"
  let (exit2, ended2) ← IO.ofExcept (← IO.wait drain2)
  let (exit3, ended3) ← IO.ofExcept (← IO.wait drain3)
  unless ended2 do
    hung "the first client of demo to end its output"
  unless ended3 do
    hung "the second client of demo to end its output"
  let handed2 := receiver2.feed exit2.toList
  let handed3 := receiver3.feed exit3.toList
  expect
      (hasBytes exit2 emptyTitle && hasBytes exit3 emptyTitle && handed2.windowTitle.isEmpty &&
        handed2.atBoundary &&
        handed3.windowTitle.isEmpty &&
        handed3.atBoundary)
      "shell exit clears the title on both attached terminals"
  c2.bye (sendDetach := false)
  c3.bye (sendDetach := false)
  waitChecks e
  lossChecks e cols rows receiver emptyTitle
  chooserChecks e cols rows
  handbackChecks e cols rows receiver
  joinChecks e cols rows receiver
  rawCleanupChecks e cols rows
  noDetachChecks e cols rows
  keyRequestChecks e cols rows
  detachFormChecks e cols rows
  scrollbackChecks e cols rows
  keptHistoryChecks e cols rows

/-- The attach suite: attach, detach, reattach, mirroring, waiting, hand-back and scrollback, a
client's death, that input reaches no record, the alerts of another session's ask, the refusal of a
daemon an older linger started and of a session with no keyboard, the look again at a daemon that
closes the attach before it lets it in, an attach that can start no thread, an attach whose terminal
takes nothing of its program's flood, takes it slowly or is written by another process too, and that
a kill waits for the program it asks to end, which only a second one ends by force, and signals
nothing a program leaves behind. The checks that wait out an alert's window, a program that saves
its work, an older daemon's silence, a wait's patience, an attach's leaving or the time it gives its
terminal to take the handback, and the attach that can start no thread, run beside the rest, each on
sessions of its own (`together`), once the secret checks, which read every file of the state
directory, have run: the alerts, which every ask of their directory bears on, the older daemons,
which serve one connection, and the patience's attached client, which samples every daemon of its
directory, each in a directory of its own (`Env.apart`). -/
def run : IO UInt32 :=
  Env.suite "attach" fun e => do
    secretChecks e
    -- one source for the pty geometry and for the off-the-screen window
    let cols : UInt32 := 80
    let rows : UInt32 := 24
    let stalled ← e.apart "stalled"
    let stalledGroup : IO Unit := do
      stalledChecks stalled cols rows
      stalledDetachChecks stalled cols rows
      stalledPasteChecks stalled cols rows
    let slow ← e.apart "slow"
    let slowGroup : IO Unit := do
      slowLeaveChecks slow cols rows false
      slowLeaveChecks slow cols rows true
      sharedChecks slow cols rows
    let ends ← e.apart "ends"
    let endsGroup : IO Unit := do
      endChecks ends cols rows false
      endChecks ends cols rows true
    together
        [alertChecks (← e.apart "alerts"), olderDaemonChecks (← e.apart "older"),
          olderSendChecks (← e.apart "sent"), stubbornKillChecks e, stoppedKillChecks e,
          savingKillChecks e, groupExitChecks e, groupWaitChecks e,
          patienceChecks (← e.apart "patience") cols rows, keylessChecks (← e.apart "keyless"),
          unboundChecks (← e.apart "unbound"), leftPasteChecks (← e.apart "left-paste") cols rows,
          heldPasteChecks (← e.apart "held-paste") cols rows false,
          heldPasteChecks (← e.apart "slow-paste") cols rows true, stalledGroup, slowGroup,
          endsGroup, threadlessChecks (← e.apart "threadless") cols rows,
          threadlessRemoteChecks (← e.apart "threadless-remote") cols rows, mainChecks e cols rows]
    e.killAll #["sb", "w2"]

end Linger.Session.Suites.Attach
