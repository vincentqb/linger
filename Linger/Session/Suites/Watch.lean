module

public import Verify.Harness
import Linger.App.CoreCode.Client
import Linger.Session.CoreCode.Checkpoint
import Linger.Session.CoreCode.Record
import Linger.Session.WorldCode.Client
import Linger.Session.WorldCode.Daemon.Loop
import Linger.Session.CoreCode.Wire

public section

namespace Linger.Session.Suites.Watch

open Verify.Harness
open Linger.Display.Status (Status)
open Linger.Session (maxClients)

private def redrawsOnly (first second drawn : List UInt8) : Bool :=
  let rest := drawn.drop first.length
  let title := rest.takeWhile (· != 0x07)
  let titled :=
    [0x1B, 0x5D, 0x32, 0x3B].isPrefixOf title &&
      (title.drop 4).all (fun b => b ≥ 0x20 && b != 0x7F) &&
      second.isPrefixOf (rest.drop (title.length + 1))
  first.isPrefixOf drawn && (second.isPrefixOf rest || titled)

private def titleOnly (bytes : List UInt8) : Bool :=
  [0x1B, 0x5D, 0x32, 0x3B].isPrefixOf bytes && bytes.getLast? == some 0x07 &&
    (bytes.drop 4).dropLast.all (fun b => b ≥ 0x20 && b != 0x7F)

private def afterRedraw (frame took : List UInt8) : Option (List UInt8) :=
  let rest := took.drop frame.length
  let title := rest.takeWhile (· != 0x07) ++ [0x07]
  if frame.isPrefixOf took && title.length ≤ rest.length && titleOnly title then
    some (rest.drop title.length)
  else none

private def afterCut (frame took : List UInt8) : Option (List UInt8) :=
  let part := took.takeWhile (· != 0x18)
  if part.length < min frame.length took.length && part.isPrefixOf frame then
    some (took.drop (part.length + 1))
  else none

private def stalledViewChecks (e : Env) (vt : Terminal.Vt.Vt) : IO Unit := do
  let long :=
    vt.feedBytes
      (String.join
          ((List.range 6000).map fun row => s!"history row {row} of a long view\r\n")).toUTF8
  let bytes := Linger.Session.Checkpoint.saveBytes ⟨long, e.dir, [], none⟩
  let first := Terminal.Render.synced long
  let leaveMs := Linger.Session.Attach.leaveMs
  let views (name : String) : IO Verify.Harness.Client := do
    IO.FS.writeBinFile s!"{e.dir}/{name}.ckpt" bytes
    e.spawn #["attach", "--read-only", name] 40 4
  let ends (name what : String) (signal : Option UInt32) (wanted : Os.Shell.Reaped) : IO Unit := do
    let viewer ← views name
    try
      let peer ← Os.Shell.ptyPeer viewer.fd
      let filler := ByteArray.mk (Array.replicate 1048576 0x78)
      let run ←
        try
          let raw ←
            await s!"the view of {name} to make its terminal raw" do
                return (← Os.Shell.echoOf viewer.fd) == some false
          let filled ← ({ viewer with fd := peer }).fill filler 1000
          let since ← Os.Shell.monotonicMs
          match signal with
          | some signal =>
            discard <| Os.Shell.signalChild viewer.pid signal
          | none =>
            viewer.detach
          let (ended, _) ← endingWithin viewer.pid (leaveMs + hangMs)
          let stayed := (← Os.Shell.monotonicMs) - since
          pure (raw, filled, ended, stayed, ← Os.Shell.echoOf viewer.fd)
        finally
          closeEverywhere peer
      let (raw, filled, ended, stayed, echoes) := run
      let held ← drain viewer.fd hangMs
      expect
          (raw && filled < filler.size && ended == some wanted && leaveMs ≤ stayed &&
            stayed < 2 * leaveMs &&
            echoes == some true &&
            !hasText held "history row 5999 " &&
            !hasBytes held (Terminal.Render.leaveAnsi 40))
          s!"{what} ends a saved view whose terminal takes nothing, its redraw unfinished, once \
            the time it gives the terminal to take the handback has passed, and before twice \
            that, the terminal's settings as before ({repr ended} after {stayed} ms; the terminal \
            took {filled} bytes more and held {held.size}, echoes={repr echoes})"
    finally
      discard <| (Os.Shell.signalChild viewer.pid Os.Shell.sigkill).toBaseIO
      viewer.bye (sendDetach := false)
      e.killAll #[name]
  let resized : IO Unit := do
    let name := "long-resized"
    let viewer ← views name
    try
      let took ← IO.mkRef ByteArray.empty
      let drawing ← viewer.awaitText took (!·.isEmpty)
      viewer.resize 12 2
      let second := Terminal.Render.synced (long.resize 12 2)
      let most := first.length + second.length
      let redrawn ←
        viewer.awaitText took fun all =>
            most < all.size && (afterRedraw first all.toList).bind (afterRedraw second) == some []
      expect (drawing && redrawn)
          s!"a saved view draws a new size that came while its terminal had yet to take most of \
            its redraw once the terminal took that one whole: read again, the terminal takes that \
            redraw and its title, the new one and its title, and nothing else \
            ({(← took.get).size} bytes, the redraws {first.length} and {second.length})"
    finally
      viewer.bye
      e.killAll #[name]
  let left : IO Unit := do
    let name := "long-left"
    let viewer ← views name
    try
      let took ← IO.mkRef ByteArray.empty
      let drawing ← viewer.awaitText took (!·.isEmpty)
      let peer ← Os.Shell.ptyPeer viewer.fd
      let leave := Terminal.Render.leaveAnsi 40
      let run ←
        try
          let keys : IO Bool := do
            unless ← Os.Shell.signalChild viewer.pid Os.Shell.sigstop do
              return false
            unless ← await s!"the view of {name} to stop" (stopped viewer.pid) do
              return false
            viewer.detach
            let holds ←
              await s!"the terminal of the view of {name} to hold the detach key" do
                  return (← Os.Shell.poll #[peer] #[Os.Shell.POLLIN] 0)[0]! &&& Os.Shell.POLLIN != 0
            return holds && (← Os.Shell.signalChild viewer.pid Os.Shell.sigcont)
          let keyed ← keys
          let handed ←
            viewer.awaitText took fun all =>
                (afterCut first all.toList).any fun rest =>
                  leave.isPrefixOf rest &&
                    (findFrom "detached from".toUTF8.toList 0 (rest.drop leave.length)).isSome
          pure (keyed, handed)
        finally
          closeEverywhere peer
      let code ← viewer.awaitExit s!"the view of {name} to end"
      expect (drawing && run.1 && run.2 && code == 0)
          s!"the detach key at a saved view with most of its redraw to write drops the rest: read \
            again, the terminal takes a part of the redraw, CAN, the handback whole and how the \
            view ended, 0 ({(← took.get).size} bytes, the redraw {first.length}; the key \
            held={run.1}, status {code})"
    finally
      discard <| (Os.Shell.signalChild viewer.pid Os.Shell.sigkill).toBaseIO
      viewer.bye (sendDetach := false)
      e.killAll #[name]
  together
      [ends "long-key" "the detach key" none (.exited 0),
        ends "long-term" "SIGTERM" (some 15) (.signaled 15), resized, left]

def checkpointChecks (e : Env) : IO Unit := do
  let vt :=
    (Terminal.Vt.Vt.init 40 4).feedBytes
      "older\r\nhistory\r\nfirst\r\nsecond\r\nthird\r\nsaved-screen-at-the-right\x1b]2;editor\x07".toUTF8
  let bytes := Linger.Session.Checkpoint.saveBytes ⟨vt, e.dir, [("saved", "yes")], none⟩
  let path := s!"{e.dir}/saved.ckpt"
  IO.FS.writeBinFile path bytes
  let viewer ← e.spawn #["attach", "--read-only", "saved"] 40 4
  try
    let screen ← IO.mkRef ByteArray.empty
    let _ ←
      viewer.awaitText screen fun output =>
          let title := ((Terminal.Vt.Vt.init 40 4).feed output.toList).windowTitle
          hasBytes output (Terminal.Render.synced vt) && has title "saved" && has title "editor" &&
            has title "~"
    let output ← screen.get
    let rendered := hasBytes output (Terminal.Render.synced vt)
    expect rendered "read-only attach replays the saved terminal and scrollback"
    if !rendered then
      return
    let title := ((Terminal.Vt.Vt.init 40 4).feed output.toList).windowTitle
    expect (has title "saved" && has title "editor" && has title "~")
        "a saved view identifies the session, application and checkpoint in its title"
    for lock in [s!"{e.dir}/saved.lock", s!"{e.dir}/.locks/saved.lock"] do
      expect (← lockFree lock) "saved viewing releases ownership after loading"
    viewer.type "echo unwanted-input\r"
    let narrowFrame := Terminal.Render.synced (vt.resize 12 2)
    let wideFrame := Terminal.Render.synced vt
    viewer.resize 12 2
    let redrawn ← IO.mkRef ByteArray.empty
    expect (← viewer.awaitText redrawn (hasBytes · narrowFrame))
        "saved viewing redraws at the viewer's terminal size"
    viewer.resize 40 4
    expect (← viewer.awaitText redrawn (hasBytes · wideFrame))
        "expanding a saved view restores the original snapshot after clipping"
    let drawn := (← redrawn.get).toList
    expect
        (redrawsOnly narrowFrame wideFrame drawn &&
          (← IO.FS.readBinFile path).toList == bytes.toList &&
          !(← System.FilePath.pathExists s!"{e.dir}/saved.sock"))
        s!"saved viewing discards input without changing the checkpoint or starting a daemon \
          ({drawn.length} bytes drawn)"
    let resizeStopped : IO Bool := do
      unless ← Os.Shell.signalChild viewer.pid Os.Shell.sigstop do
        return false
      unless ← await s!"the viewer {viewer.pid} to stop" (stopped viewer.pid) do
        return false
      viewer.resize 12 2
      viewer.resize 40 4
      unless ← Os.Shell.signalChild viewer.pid Os.Shell.sigcont do
        return false
      await s!"the viewer {viewer.pid} to run again" (return !(← stopped viewer.pid))
    let resumed ← resizeStopped
    let told ← IO.mkRef ByteArray.empty
    let redrawnAgain ← viewer.awaitText told (hasBytes · wideFrame)
    expect (resumed && redrawnAgain)
        "a saved view redraws from its snapshot for a resize SIGWINCH tells, one that ends at the \
          size it began at too"
    viewer.detach
    let back ← drain viewer.fd hangMs
    expect
        ((← viewer.awaitExit) == 0 && hasBytes back (Terminal.Render.leaveFrom true 40) &&
          (← IO.FS.readBinFile path).toList == bytes.toList)
        "saved viewing detaches with canonical terminal handback and unchanged checkpoint"
  finally
    viewer.bye
    e.killAll #["--read-only"]
  IO.FS.writeBinFile s!"{e.dir}/done.ckpt" bytes
  IO.FS.writeBinFile s!"{e.dir}/done.end"
      (ByteArray.mk (Linger.Session.Record.encode (.ended (.exited 3))).toArray)
  let done ← e.spawn #["attach", "--read-only", "done"] 40 4
  try
    let titleOf := fun (output : ByteArray) =>
      ((Terminal.Vt.Vt.init 40 4).feed output.toList).windowTitle
    let screen ← IO.mkRef ByteArray.empty
    let titled ←
      done.awaitText screen
          (fun output =>
            has (titleOf output) (String.singleton (Linger.Display.Status.icon .exitedBad)))
    let title := titleOf (← screen.get)
    expect
        (titled && has title "done" &&
          !has title (String.singleton (Linger.Display.Status.icon .resumable)) &&
          (← e.state "done") == .exitedBad)
        s!"a saved view of an ended session shows its ending in the title ({title})"
    done.detach
    let told ← drainStr done.fd hangMs
    expect
        (has told "ended (status 3)" && (← e.status "done") == ⟨.unread, .exitedBad⟩ &&
          (← System.FilePath.pathExists s!"{e.dir}/done.ckpt") &&
          (← System.FilePath.pathExists s!"{e.dir}/done.end"))
        s!"a watcher that leaves an ended session's view keeps it saved, its ending news still \
          ({told})"
  finally
    done.bye
  e.killAll #["done"]
  let pinned ← e.spawnEnv #["LINGER_NO_DETACH_KEY=1"] #["attach", "--read-only", "saved"] 40 4
  try
    let _ ← pinned.awaitText (← IO.mkRef ByteArray.empty) (hasBytes · (Terminal.Render.synced vt))
    pinned.detach
    let back ← drain pinned.fd hangMs
    expect ((← pinned.awaitExit) == 0 && hasText back "detached from")
        "ctrl-\\ leaves a saved view even with LINGER_NO_DETACH_KEY set"
  finally
    pinned.bye
  for (cols, rows, expected) in [(0, 0, vt), (0, 2, vt.resize 40 2), (12, 0, vt.resize 12 4)] do
    let unsized ← e.spawn #["attach", "--read-only", "saved"] cols rows
    try
      let output ← IO.mkRef ByteArray.empty
      expect (← unsized.awaitText output (hasBytes · (Terminal.Render.synced expected)))
          s!"saved viewing uses checkpoint dimensions when terminal size is unspecified ({cols}x{rows})"
    finally
      unsized.bye
  IO.FS.writeBinFile s!"{e.dir}/owned.ckpt" bytes
  let refused (name lock : String) : IO Unit := do
    let fd ← holdLock 0o600 lock
    unless fd ≥ 0 do
      throw (IO.userError s!"fixture lock unavailable: {lock}")
    try
      let blocked ← e.spawn #["attach", "--read-only", name] 40 4
      try
        let output ← drain blocked.fd hangMs
        expect
            ((← blocked.awaitExit) == 1 && hasText output "owned by another process" &&
              !hasBytes output (Terminal.Render.synced vt))
            "read-only attach refuses a checkpoint still owned by a daemon"
      finally
        blocked.bye
    finally
      closeEverywhere fd.toUInt64.toUInt32
  IO.FS.createDirAll s!"{e.dir}/.locks"
  together [refused "saved" s!"{e.dir}/saved.lock", refused "owned" s!"{e.dir}/.locks/owned.lock"]
  e.killAll #["owned"]
  IO.FS.writeBinFile s!"{e.dir}/bad.ckpt" ⟨#[1, 2, 3]⟩
  let bad ← e.spawn #["attach", "--read-only", "bad"]
  try
    let err ← drainStr bad.fd hangMs
    expect ((← bad.awaitExit) == 1 && has err "does not decode")
        "read-only attach rejects corrupt checkpoint bytes, and says so"
  finally
    bad.bye
  IO.FS.writeBinFile s!"{e.dir}/--read-only.ckpt" bytes
  let literal ← e.spawn #["attach", "--read-only", "--", "--read-only"] 40 4
  try
    let output ← IO.mkRef ByteArray.empty
    expect
        ((← literal.awaitText output (hasBytes · (Terminal.Render.synced vt))) &&
          !(← System.FilePath.pathExists s!"{e.dir}/--read-only.sock"))
        "an option-like name remains an exact read-only target after --"
  finally
    literal.bye
  IO.FS.writeBinFile s!"{e.dir}/--history.ckpt" bytes
  let (literalRc, literalText, _) ← e.cli #["capture", "--", "--history"]
  expect (literalRc == 0 && literalText.toUTF8.toList == Terminal.Render.screenText vt)
      "capture -- distinguishes the literal --history name from its option"
  let chooser ←
    e.spawnEnv #[s!"XDG_CONFIG_HOME={e.dir}/config", "NO_COLOR=1"] #["attach", "--read-only"] 100 24
  try
    let initial ← IO.mkRef ByteArray.empty
    let offered ←
      chooser.awaitText initial
          (fun bytes => hasText bytes "Find a session" && hasText bytes "saved")
    expect (offered && !hasText (← initial.get) "Create")
        "the read-only chooser offers existing sessions without creation"
    chooser.type "no-match\r"
    let noMatch ← chooser.awaitText (← IO.mkRef ByteArray.empty) (hasText · "No matching sessions")
    chooser.type "\x15saved\r"
    let selected ←
      chooser.awaitText (← IO.mkRef ByteArray.empty)
          (hasBytes · (Terminal.Render.synced (vt.resize 100 24)))
    expect (noMatch && selected && !(← System.FilePath.pathExists s!"{e.dir}/no-match.sock"))
        "Enter on an unmatched read-only query cannot create a session"
    expect (selected && !(← System.FilePath.pathExists s!"{e.dir}/saved.sock"))
        "read-only selection opens the checkpoint without resuming a program"
    chooser.detach
    let returned ← chooser.awaitText (← IO.mkRef ByteArray.empty) (hasText · "Find a session")
    chooser.type "\x1b"
    let _ ← drainToEnd chooser.fd "the cancelled chooser to end its output"
    expect (returned && (← chooser.awaitExit "the cancelled chooser to exit") == 130)
        "detaching a saved view returns to the read-only chooser"
  finally
    chooser.bye
    e.killAll #["saved", "no-match", "--read-only"]
  stalledViewChecks e vt

private def echoes : String :=
  "trap 'exit 7' HUP; echo up; while read -r line; do echo \"got-$line\"; done; exit 7"

private def types (person : Client) (due : Nat) : IO Bool := do
  let left : IO Nat := return due - (← Os.Shell.monotonicMs)
  let drawn ←
    person.awaitText (← IO.mkRef ByteArray.empty) (hasBytes · Terminal.Render.syncEnd) (what :=
        "an attach beside a crowd to draw its first frame") (ms := ← left)
  if !drawn then
    return false
  person.type "typed\r"
  person.awaitNeedle "got-typed" (← left)

private def waitsKeepNobodyOut (e : Env) : IO Unit := do
  let e ← e.apart "waits"
  let crowd := maxClients + 6
  let waits ← IO.mkRef ([] : List Beside)
  try
    let (began, _, _) ← e.cli #["start", "crowd", "/bin/sh", "-c", echoes]
    let some served ← e.served "crowd" | throw (IO.userError "no daemon answered for 'crowd'")
    let worker := served.worker.getD served.holder
    let before := (← socketsHeld worker.pid).getD 0
    try
      discard <| worker.signal Os.Shell.sigstop
      for _ in [:crowd] do
        let wait ← e.beside #["wait", "crowd"]
        waits.modify (wait :: ·)
      for wait in ← waits.get do
        discard <| wait.says (Linger.App.client.waitingSays "crowd" false)
    finally
      discard <| worker.signal Os.Shell.sigcont
      served.close
    discard <|
        await s!"the daemon to hold {maxClients / 2} waits"
          (return (← socketsHeld worker.pid).all (before + maxClients / 2 ≤ ·))
    let due := (← Os.Shell.monotonicMs) + hangMs
    let run (args : Array String) : IO (Option UInt32 × String) := do
      let did ← e.cliTimeout args (due - (← Os.Shell.monotonicMs))
      return (did.map (·.1), (did.map (·.2.1)).getD "")
    let person ← e.spawn #["attach", "crowd"]
    let typed ← types person due
    let (sendRc, _) ← run #["send", "crowd", "sent\n"]
    let sent ← person.awaitNeedle "got-sent" (due - (← Os.Shell.monotonicMs))
    let (captureRc, screen) ← run #["capture", "crowd"]
    let (renameRc, _) ← run #["rename", "crowd", "later"]
    person.bye
    expect
        (began == 0 && typed && sendRc == some 0 && sent && captureRc == some 0 &&
          has screen "got-sent" &&
          renameRc == some 0)
        s!"an attach, a send, a capture and a rename each work while {crowd} commands wait for the \
          session's end (attach {typed}, send {sendRc}, capture {captureRc}, rename {renameRc})"
    let waiting := (← (← waits.get).filterM fun wait => return !(← wait.ended)).length
    let (killRc, _) ← run #["kill", "later"]
    let mut startRc : Option UInt32 := none
    while killRc == some 0 && startRc != some 0 && (← Os.Shell.monotonicMs) < due do
      startRc := (← run #["start", "later", "/bin/sh", "-c", "exec sleep 600"]).1
    let ends ←
      if killRc == some 0 then
        (← waits.get).mapM (·.finish "a wait for the killed session to end")
      else
        pure []
    let answers := (ends.map (·.1)).eraseDups
    expect (waiting == crowd && killRc == some 0 && startRc == some 0 && answers == [some 7])
        s!"a kill works while they wait, and each says how that session ended, though another \
          starts under its name at once ({waiting} waited, kill {killRc}, start {startRc}, \
          {answers}, {(ends.map (·.2)).eraseDups})"
  finally
    for wait in ← waits.get do
      reapOrKill wait.child 0
    e.killAll #["crowd", "later"]

private def watchersKeepNobodyOut (e : Env) : IO Unit := do
  let e ← e.apart "watchers"
  let kept := maxClients / 2
  let over := 8
  let watchers ← IO.mkRef ([] : List Client)
  try
    let (began, _, _) ← e.cli #["start", "crowd", "/bin/sh", "-c", echoes]
    for _ in [:kept + over] do
      let watcher ← e.spawn #["attach", "--read-only", "crowd"]
      watchers.modify (watcher :: ·)
    let gone ← IO.mkRef ([] : List (Bool × Int64))
    let reapGone : IO Unit := do
      for watcher in ← watchers.get do
        let status ← Os.Shell.waitpidNohang watcher.pid
        if status != -1 then
          let said ← drainStr watcher.fd hangMs
          gone.modify ((has said Linger.Session.Shell.Daemon.crowded, status) :: ·)
          Os.Shell.close watcher.fd
          watchers.modify (·.filter (·.pid != watcher.pid))
    discard <|
        await s!"{over} watchers to be let go" do
          reapGone
          return (← gone.get).length ≥ over
    let person ← e.spawn #["attach", "crowd"]
    let typed ← types person ((← Os.Shell.monotonicMs) + hangMs)
    reapGone
    let told ← gone.get
    let clients ← e.info "crowd" "clients"
    person.bye
    expect (began == 0 && typed && clients == some (toString (kept + 1)))
        s!"an attach types while {kept + over} others watch the session, of which its daemon keeps \
          {kept} (start {began}, {typed}, {clients} clients)"
    expect (told.length == over && told.all (· == (true, 1)))
        s!"each watcher past them is told why it is let go ({told.length}, {told.eraseDups})"
  finally
    for watcher in ← watchers.get do
      watcher.bye (sendDetach := false)
    e.killAll #["crowd"]

def crowdChecks (e : Env) : IO Unit := do
  waitsKeepNobodyOut e
  watchersKeepNobodyOut e

def runCrowd : IO UInt32 := Env.suite "watch-crowd" crowdChecks

def runCheckpoint : IO UInt32 := Env.suite "watch-checkpoint" checkpointChecks

def run : IO UInt32 :=
  Env.suite "watch" fun e => do
    let missing ← e.spawn #["attach", "--read-only", "nosuch"]
    let err ← drainStr missing.fd hangMs
    let rc ← missing.reap
    missing.bye (sendDetach := false)
    expect (rc == 127) "read-only attach to a missing session exits 127"
    expect (has err "no session 'nosuch'") "read-only attach reports the exact missing session"
    expect (!has (← e.out #["ls"]) "nosuch") "read-only attach creates no session"
    let real ← e.spawn #["attach", "w"] 80 24
    let _ ← real.awaitFrame "the attach to w to draw its first frame"
    expect ((← e.info "w" "cols") == some "80") "session starts 80 wide"
    let obs ← e.spawn #["attach", "--read-only", "w"] 100 30
    let _ ← obs.awaitFrame "the watcher's attach to w to draw its first frame"
    expect ((← e.info "w" "clients") == some "2")
        "the watcher counts as a client (so it really is attached)"
    expect ((← e.info "w" "cols") == some "80" && (← e.info "w" "rows") == some "24")
        "a 100x30 watcher does not resize the session (guard A)"
    let typist ← e.spawn #["attach", "--read-only", "w"] 100 30
    let _ ← typist.awaitFrame "the typist's attach to w to draw its first frame"
    let typing ← e.awaitClients "w" 3
    typist.resize 120 40
    typist.type "echo wmark-$((21+21))\r"
    typist.detach
    let typistRc ← typist.awaitExit "the typist to leave w"
    typist.bye (sendDetach := false)
    let left ← e.awaitClients "w" 2
    expect
        (typing && typistRc == 0 && left && (← e.info "w" "cols") == some "80" &&
          (← e.info "w" "rows") == some "24")
        "resizing the watcher's terminal does not resize the session"
    real.type "echo mirror-$((20+22))\r"
    let mirrored ← IO.mkRef ByteArray.empty
    expect (← obs.awaitText mirrored (hasText · "mirror-42"))
        "the watcher mirrors the session output"
    expect (!has (← e.out #["capture", "--history", "w"]) "wmark-42")
        "the watcher's keyboard does not reach the pty"
    let raw ← Os.Shell.unixConnect s!"{e.dir}/w.sock"
    expect (raw matches .ok _) "a raw watcher connects to the session"
    let watcherFd ← connectedOr "the raw watcher" raw
    Linger.Session.Shell.Client.sendMsg watcherFd (.attach .readOnly 100 30)
    expect (← e.awaitClients "w" 3) "the raw watcher is attached"
    let stream ← IO.mkRef ByteArray.empty
    let errors : String → IO Nat := fun why => do
      let msgs := (({} : Linger.Session.Wire.Decoder).feed (← stream.get).toList).2
      return (msgs.filter (· == .err why.toUTF8.toList)).length
    let refusedWith : String → Linger.Session.Wire.Msg → IO Bool := fun why m => do
      let before ← errors why
      Linger.Session.Shell.Client.sendMsg watcherFd m
      await s!"the daemon to refuse the raw watcher with {why}" do
          let ready ← Os.Shell.poll #[watcherFd] #[Os.Shell.POLLIN] 100
          if ready[0]! &&& Os.Shell.POLLIN != 0 then
            if let some bytes← Os.Shell.read watcherFd 65536 then
              stream.modify (· ++ bytes)
          return (← errors why) == before + 1
    let refused := refusedWith "read-only"
    Linger.Session.Shell.Client.sendMsg watcherFd
        (.unknown 0 "echo rawmark-$((21+21))\r".toUTF8.toList)
    expect (← refused .detachAll) "a watcher's request to disconnect every client is refused"
    expect (← refused .kill) "a watcher's request to end the session is refused"
    expect (← refusedWith "unknown message" (.unknown 99 [1, 2, 3]))
        "a message the daemon does not know is refused"
    expect ((← e.info "w" "wire") == some (toString Linger.Session.Wire.protocol))
        "info reports the wire protocol level as wire"
    let _ ← e.cli #["send", "w", "echo after-$((1+1))\n"]
    let ranAfter ← e.awaitCapture "w" "after-2"
    expect
        (ranAfter && !has (← e.out #["capture", "--history", "w"]) "rawmark-42" &&
          (← e.info "w" "cols") == some "80")
        "a read-only attach with a size of its own can neither type nor size the session"
    expect ((← e.info "w" "clients") == some "3" && has (← e.out #["ls"]) "w")
        "the session keeps its program and its clients"
    Os.Shell.close watcherFd
    expect (← e.awaitClients "w" 2) "the raw watcher left"
    real.bye
    expect (← e.awaitClients "w" 1) "only the watcher is left"
    let _ ← e.cli #["send", "w", "exec sh -c 'printf quiet-$((3+4)); exec sleep 600'\n"]
    let _ ←
      obs.awaitText (← IO.mkRef ByteArray.empty) (titledAfter · "quiet-7") (what :=
          "the watcher to show the last output of w and then its title")
    let (rzc, _, _) ← e.cli #["resize", "w", "90", "25"]
    expect (rzc == 0 && (← e.info "w" "cols") == some "90")
        "a watcher does not own the size, so `linger resize` applies"
    obs.detach
    let back ← drain obs.fd hangMs
    let backStr := String.fromUTF8? back |>.getD ""
    expect (has backStr "detached from") "ctrl-\\ detaches the watcher"
    let leave := Terminal.Render.leaveFrom true 100
    expect (startsWithBytes back (leave.take 2))
        "a watcher hands the terminal back too, from between sequences with no CAN (its leading ST)"
    expect (hasBytes back leave) "the watcher writes the handback verbatim, byte for byte"
    obs.bye (sendDetach := false)
    expect (has (← e.out #["ls"]) "w") "the session survives the watcher leaving"
    let pinned ← e.spawnEnv #["LINGER_NO_DETACH_KEY=1"] #["attach", "--read-only", "w"] 80 24
    let _ ← pinned.awaitFrame "the pinned watcher's attach to w to draw its first frame"
    pinned.detach
    let pinnedBack ← drain pinned.fd hangMs
    expect ((← pinned.awaitExit) == 0 && hasText pinnedBack "detached from")
        "ctrl-\\ leaves a live read-only view even with LINGER_NO_DETACH_KEY set"
    pinned.bye (sendDetach := false)
    let _ ←
      e.cli #["start", "w-seen", "/bin/sh", "-c", "seq 100; echo unread-marker; exec sleep 600"]
    expect (← await "w-seen to be unread" (return (← e.attention "w-seen") == .unread))
        "output with nobody watching reads unread"
    let obs2 ← e.spawn #["attach", "--read-only", "w-seen"] 80 24
    let _ ← obs2.awaitFrame "the watcher's attach to w-seen to draw its first frame"
    obs2.bye
    expect (← await "w-seen to be read" (return (← e.attention "w-seen") != .unread))
        "watching marks the session seen (a read-only verb that writes)"
    e.typeIn "watch-lost" #["sleep", "600"]
    let lost ← e.spawn #["attach", "--read-only", "watch-lost"] 80 24
    let _ ← lost.awaitFrame "the watcher's attach to watch-lost to draw its first frame"
    unless (← e.crashDaemon "watch-lost") do
      throw (IO.userError "watch-lost daemon did not crash")
    let lostOut ← drainStr lost.fd hangMs
    let lostCode ← lost.awaitExit
    expect (lostCode == 1 && has lostOut "connection lost")
        "read-only attach exits 1 when its daemon disappears"
    lost.bye (sendDetach := false)
    e.killAll #["w", "w-seen"]
    crowdChecks e
    checkpointChecks e

end Linger.Session.Suites.Watch
