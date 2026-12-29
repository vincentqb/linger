module

public import Verify.Harness
import Linger.App.CoreCode.Cli
import Linger.App.CoreCode.Client
import Linger.App.WorldCode.Api
import Linger.Session.CoreCode.Checkpoint
import Linger.Session.CoreCode.Hold
import Linger.Session.CoreCode.Process
public import Linger.Session.CoreCode.Machine -- shake: keep (the compiler unfolds `impl.State` publicly)
import Linger.Session.Suites.Upgrade
import Linger.Session.Suites.Worker
import Linger.Session.WorldCode.Daemon.Hold

public section

/-! # Linger.Session.Suites.Crash — a session's worker ends at any instant and costs it nothing

Two processes serve a session (`Linger/Session/CoreSpec/Hold.lean`): its holder, which keeps the
program and its terminal, and its worker, which does all the rest. Each check here ends one of them
with a signal it cannot hear, at an instant of the check's choosing, and looks at what the session
then shows: what the program wrote and was typed and sent, whole, in order and once; a sequence it
was within; its end; the checkpoint a save was within; and what a waiting command is told. -/

namespace Linger.Session.Suites.Crash

open Verify.Harness
open Os.Shell

/-- SIGABRT, which ends a process as its own abort does. -/
private def sigabrt : UInt32 := 6

/-- The worker of the holder `holder` (`workerOf`), found among the children Linux names of a
process where it does, since `ps` reads every process of the host, for seconds on a busy one. A
child that ends meanwhile may hide another, so its caller looks again. -/
private def workerNow (holder : UInt32) : IO (Option UInt32) := do
  let named : IO (List UInt32) := do
    let mut children : List UInt32 := []
    for task in ← System.FilePath.readDir s!"/proc/{holder}/task" do
      let line ← IO.FS.readFile (task.path / "children")
      children := children ++ (line.splitOn " ").filterMap (·.toNat?.map (·.toUInt32))
    return children
  let .ok children ← named.toBaseIO | workerOf holder
  children.findM? fun child => do
      return ((← (cmdlineOf child).toBaseIO).toOption.getD []).contains "__work"

/-- End the worker of the holder `holder` with `sig`, SIGKILL unless a check says another, through a
pin, once it has one, and wait until it is gone: its pid, or none when no worker was there, or the
one there not gone, within the hang guard. -/
def killWorker (e : Env) (holder : UInt32) (sig : UInt32 := sigkill) : IO (Option UInt32) := do
  let held ← IO.mkRef (none : Option Pin)
  discard <|
      await s!"the holder {holder} to have a worker" do
        if let some pid← workerNow holder then
          held.set (← pin pid (e.owns pid))
        return (← held.get).isSome
  let some worker ← held.get | return none
  try
    return if ← signalEnds worker sig s!"the worker {worker.pid}, killed, to be gone" then
        some worker.pid
      else none
  finally
    worker.close

/-- How many children of the process `parent` have ended and are yet to be reaped. -/
private def unreaped (parent : UInt32) : IO Nat := do
  let out ← IO.Process.output { cmd := "ps", args := #["-A", "-o", "ppid=", "-o", "stat="] }
  return ((lines out.stdout).filter fun line =>
        match (line.splitOn " ").filter (· != "") with
        | [ppid, stat] => ppid == toString parent && stat.startsWith "Z"
        | _ => false).length

/-- The end record of the session `name` of this directory, decoded, if it decodes. -/
private def endOf (e : Env) (name : String) : IO (Option Linger.Session.Record) := do
  return ((← (IO.FS.readBinFile s!"{e.dir}/{name}.end").toBaseIO).toOption.map (·.toList)).bind
      Linger.Session.Record.decode

/-- The numbers a text holds one a line, in order. -/
private def numbers (text : String) : List Nat :=
  (lines text).filterMap (·.trimAscii.toString.toNat?)

/-- How many lines the storm's program writes, twenty at a time. -/
private def stormLines : Nat := 3000

/-- How many workers the storm kills. -/
private def stormKills : Nat := 8

/-- A program writes numbered lines while the check kills its session's worker over and over, each
time once the program wrote a share more of them, and types a numbered word after each kill: the
history holds every line, whole, in order and once, and the program reads every word, in order and
once; and the holder, the same process as the program is, has reaped each of those workers. -/
private def storm (e : Env) : IO Unit := do
  let name := "storm"
  let typed := s!"{e.dir}/storm.typed"
  let script :=
    s!"stty raw -echo opost onlcr; (i=0; while [ \"$i\" -lt {stormLines} ]; do i=$((i + 1)); " ++
      "echo \"$i\"; if [ $((i % 20)) = 0 ]; then sleep 0.05; fi; done; echo done) & " ++
      s!"exec cat > {shellQuote typed}"
  try
    let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", script]
    let some holder ← e.holderPid name | throw (IO.userError s!"no holder of '{name}'")
    let program ← e.info name "pid"
    let mut killed : List UInt32 := []
    let mut refused : List String := []
    let mut among := true
    for k in [1:stormKills + 1] do
      let share := k * stormLines / (stormKills + 2)
      among :=
        among &&
          (←
            await s!"the program of {name} to write its line {share}"
                (return (numbers (← e.out #["capture", name])).any (share ≤ ·)))
      if let some pid← killWorker e holder then
        killed := killed ++ [pid]
      let (rc, _, err) ← e.cli #["send", name, s!"<{k}>"]
      if rc != 0 then
        refused := refused ++ [s!"{k}: {rc} {err.trimAscii}"]
    let ended ←
      await s!"the history of {name} to hold its last line"
          (return has (← e.out #["capture", "--history", name]) "done")
    let wrote := numbers (← e.out #["capture", "--history", name])
    let words := String.join ((List.range stormKills).map fun k => s!"<{k + 1}>")
    let read ←
      await s!"the program of {name} to read every word"
          (return (← readText typed).length ≥ words.length)
    let got ← readText typed
    let whole := wrote == (List.range stormLines).map (· + 1)
    expect
        (startRc == 0 && ended && among && killed.length == stormKills &&
          killed.eraseDups == killed)
        s!"each of {stormKills} workers killed one after another, among the program's writes, was \
          one of its own ({killed})"
    expect whole
        s!"the history holds every line the program wrote across those kills, in order and once \
          ({wrote.length} of {stormLines})"
    expect (refused.isEmpty && read && got == words)
        s!"what each send typed after a kill reaches the program in order and once ({got}; \
          {refused})"
    let reaped ← await s!"{name}'s holder to reap its workers" (return (← unreaped holder) == 0)
    expect
        (program.isSome && (← e.info name "pid") == program && (← e.holderPid name) == holder &&
          reaped)
        "the program and its holder are the same across those kills, and it reaped each worker"
  finally
    e.killAll #[name]

/-- A send of standard input whose session's worker is killed between two parts of it is done, and
the program reads all of it, in order. -/
private def sent (e : Env) : IO Unit := do
  let name := "sent"
  let typed := s!"{e.dir}/{name}.typed"
  -- more than a connection holds
  let part := String.join ((List.range 100000).map fun i => s!"{i} ")
  let reads (length : Nat) : IO Bool :=
    await s!"the program of {name} to read {length} bytes" do
      return (← (System.FilePath.metadata typed).toBaseIO).toOption.any (·.byteSize.toNat ≥ length)
  try
    let script := s!"stty raw -echo; echo up; exec cat > {shellQuote typed}"
    let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", script]
    let up ← e.awaitCapture name "up"
    let some holder ← e.holderPid name | throw (IO.userError s!"no holder of '{name}'")
    let (input, send) ← e.sending name
    input.putStr part
    input.flush
    let halfway ← reads part.length
    let ended ← killWorker e holder
    -- a send that ended reads no more of it
    try
      input.putStr part
      input.flush
    catch _ =>
      pure ()
    let (code, said) ← send.finish s!"the send of standard input to {name} to end"
    let whole ← reads (2 * part.length)
    let read ← readText typed
    expect
        (startRc == 0 && up && halfway && ended.isSome && code == some 0 && whole &&
          read == part ++ part)
        s!"a send of standard input is done though the worker of its session is killed between two \
          parts of it, and the program reads all of it, in order (exit {code}: {said.quote}; read \
          {read.length}, the same: {read == part ++ part})"
  finally
    e.killAll #[name]

/-- A worker killed while its program is within a control sequence: the next one, which steps again
what the session read since it was last packed, shows the sequence's end as the first would have. -/
private def within (e : Env) : IO Unit := do
  let name := "within"
  let script := "stty -echo; printf 'n1 \\033[3'; read -r line; printf '1mred'; exec sleep 600"
  try
    let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", script]
    let begun ← e.awaitCapture name "n1"
    let some holder ← e.holderPid name | throw (IO.userError s!"no holder of '{name}'")
    let killed ← killWorker e holder
    let (sendRc, _, _) ← e.cli #["send", name, "\n"]
    let ended ← e.awaitCapture name "red"
    let shown := ((lines (← e.out #["capture", name])).headD "").trimAscii.toString
    expect (startRc == 0 && begun && killed.isSome && sendRc == 0 && ended && shown == "n1 red")
        s!"a sequence the program was within as its session's worker was killed ends as it would \
          have ({shown.quote})"
  finally
    e.killAll #[name]

/-- A session started from a binary whose file is then removed: when its worker is killed, its
holder starts the next one from its own image, which outlives the file on a host with `/proc`, and
the session's log says why the binary's file gave none. -/
private def removedBinary (e : Env) : IO Unit := do
  let name := "removed"
  let copy := s!"{e.dir}/removed-linger"
  try
    discard <| IO.Process.output { cmd := "cp", args := #[e.bin, copy] }
    let started ← Upgrade.runAs e copy #["start", name, "/bin/cat"]
    let (firstRc, _, _) ← e.cli #["send", name, "first\n"]
    let first ← e.awaitCapture name "first"
    let some holder ← e.holderPid name | throw (IO.userError s!"no holder of '{name}'")
    IO.FS.removeFile copy
    let outlives ← System.FilePath.pathExists "/proc/self/exe"
    unless outlives do
      -- the holder can start no worker without the file: put it back
      discard <| IO.Process.output { cmd := "cp", args := #[e.bin, copy] }
    let killed ← killWorker e holder
    let (secondRc, _, _) ← e.cli #["send", name, "second\n"]
    let second ← e.awaitCapture name "second"
    let kept := has (← e.out #["capture", name]) "first"
    expectMeasured outlives
        ((started.map (·.1)) == some 0 && firstRc == 0 && first && killed.isSome && secondRc == 0 &&
          second &&
          kept)
        "a session whose binary's file is gone gets its next worker from its holder's own image"
    let why := "its worker could not start: execve: "
    let told ←
      if outlives then
        await s!"the log of {name} to say {why}" (return has (← e.log name) why)
      else
        pure false
    expectMeasured outlives told
        "the log of a session whose binary's file is gone says why it gave no worker"
  finally
    e.killAll #[name]

/-- An image an upgrade starts that ends after its first round, more than a second after its start,
each time it is started (`briefWorker`): the holder starts it again, since it said a round, and then
a worker of its own image, which serves the session on, though the workers before it ended far
apart. -/
private def briefImage (e : Env) : IO Unit := do
  let name := "brief"
  let target := s!"{e.dir}/brief-linger"
  let runs := s!"{e.dir}/brief.runs"
  let suites := (← IO.appPath).toString
  try
    writeProgram target
        ("#!/bin/bash\ncase \" $* \" in\n" ++
          s!"*' __work '*) echo run >> {shellQuote runs}; exec {shellQuote suites} --brief-worker \"$0\" \"$@\" ;;\n" ++
          s!"esac\nexec {shellQuote e.bin} \"$@\"\n")
    let (startRc, _, _) ← e.cli #["start", name, "/bin/cat"]
    let (firstRc, _, _) ← e.cli #["send", name, "first\n"]
    let first ← e.awaitCapture name "first"
    let answer ← Upgrade.askUpgrade s!"{e.dir}/{name}.sock" target
    let (secondRc, _, _) ← e.cli #["send", name, "second\n"]
    let second ← e.awaitCapture name "second"
    let kept := has (← e.out #["capture", name]) "first"
    let ran := (lines (← readText runs)).length
    let image ← Upgrade.imageOf ((← e.daemonPid name).getD 0)
    expect
        (startRc == 0 && firstRc == 0 && first && answer == some "the connection closed" &&
          secondRc == 0 &&
          second &&
          kept &&
          ran == 2 &&
          image.all (· == (← IO.FS.realPath e.bin).toString))
        s!"an image that ends after its first round, each time, gives way to the holder's own \
          ({answer}; it ran {ran} times; {image})"
  finally
    e.killAll #[name]

/-- Upgrades to a binary that is gone once it answered which handoff formats it reads, so that each
exec of it fails, while the program floods numbered lines: the worker says so and goes on, the same
process, from where it was. What its holder told it as it packed the session, which a flood makes
sure of, is told again, and the history holds each line once, in order, as far back as it goes; and
the program reads what is typed next. -/
private def failedExec (e : Env) : IO Unit := do
  let name := "unexecuted"
  let target := s!"{e.dir}/unexecuted-linger"
  let stop := s!"{e.dir}/unexecuted.stop"
  let script :=
    s!"stty -echo; i=0; while [ ! -e {shellQuote stop} ] && [ \"$i\" -lt 2000000 ]; do " ++
      "i=$((i + 1)); echo \"$i\"; done; echo \"wrote $i\"; exec cat"
  try
    let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", script]
    let begun ←
      await s!"the program of {name} to write"
          (return !(numbers (← e.out #["capture", name])).isEmpty)
    let before ← e.daemonPid name
    let mut answers : List (Option String) := []
    let mut gone := true
    for _ in [0:3] do
      writeProgram target ("#!/bin/bash\n" ++ s!"rm -- \"$0\"\nexec {shellQuote e.bin} \"$@\"\n")
      answers := answers ++ [← Upgrade.askUpgrade s!"{e.dir}/{name}.sock" target]
      gone := gone && !(← System.FilePath.pathExists target)
    IO.FS.writeFile stop ""
    let ended ← e.awaitCapture name "wrote"
    let history ← e.out #["capture", "--history", name]
    let (sendRc, _, _) ← e.cli #["send", name, "typed\n"]
    let read ← e.awaitCapture name "typed"
    let after ← e.daemonPid name
    expect
        (startRc == 0 && begun && gone &&
          answers.all (·.any (has · "could not replace the daemon")) &&
          sendRc == 0 &&
          read &&
          before.isSome &&
          after == before)
        s!"an upgrade whose exec fails leaves the session to the worker it asked ({answers}; \
          {before}, {after})"
    let kept := numbers history
    let next := (kept.zip (kept.drop 1)).find? fun (one, other) => other != one + 1
    expect
        (ended && kept.length > 1 && next.isNone &&
          has history s!"\nwrote {kept.getLast?.getD 0}\n")
        s!"the history holds each line the program wrote across those upgrades once, in order \
          ({kept.length} lines kept, from {kept.head?} to {kept.getLast?}; out of order {next})"
  finally
    e.killAll #[name]

/-- The soft and the hard limit of the cores the running process `pid` dumps, as Linux's `/proc`
says them, each a number of bytes or `unlimited`: none where it says none. -/
private def coreLimits (pid : UInt32) : IO (Option (String × String)) := do
  let key := "Max core file size"
  let some line :=
    (lines (← readText s!"/proc/{pid}/limits")).find? (·.startsWith key) | return none
  match ((line.drop key.length).toString.splitOn " ").filter (!·.isEmpty) with
  | soft :: hard :: _ =>
    return some (soft, hard)
  | _ =>
    return none

/-- A worker that aborts, as one that crashes does, dumps no core, which would hold its session up
for as long as the system takes to write one: the next worker takes the session up. The soft limit
of a core is 0 for the holder and its workers, and the hard one stays; the session's program keeps
the limits its starter has. -/
private def aborted (e : Env) : IO Unit := do
  let name := "aborted"
  try
    let (startRc, _, _) ← e.cli #["start", name, "/bin/cat"]
    let (firstRc, _, _) ← e.cli #["send", name, "first\n"]
    let first ← e.awaitCapture name "first"
    let some holder ← e.holderPid name | throw (IO.userError s!"no holder of '{name}'")
    let killed ← killWorker e holder sigabrt
    let (secondRc, _, _) ← e.cli #["send", name, "second\n"]
    let second ← e.awaitCapture name "second"
    let kept := has (← e.out #["capture", name]) "first"
    expect
        (startRc == 0 && firstRc == 0 && first && killed.isSome && secondRc == 0 && second && kept)
        s!"a worker that aborts is gone at once, and the next one goes on from there ({killed})"
    let own ← coreLimits (← IO.Process.getPID)
    let program ← coreLimits ((← e.info name "pid").bind (·.toNat?) |>.getD 0).toUInt32
    let of (pid : Option UInt32) : IO (Option (String × String)) := do
      let some pid := pid | return none
      coreLimits pid
    let held ← of holder
    let worked ← of (← workerOf holder)
    let none' := own.map fun (_, hard) => ("0", hard)
    expectMeasured own.isSome (held == none' && worked == none' && program == own)
        s!"a session's holder and its workers dump no core, and its program keeps its starter's \
          limit (holder {held}, worker {worked}, program {program}, the suite {own})"
  finally
    e.killAll #[name]

/-- A worker whose holder keeps many notes of its rounds packs the session anew, on a thread of its
own, and goes on meanwhile: it then says what it packed and how many of its rounds came after. Told
all it said, linger's holder starts the next worker from that base and the notes of those rounds,
and that worker takes up the very session this one goes on with, packed the same to a byte. -/
private def packsAnew : IO Unit := do
  let boot := Linger.Session.State.boot (Terminal.Vt.Vt.init 80 24) [] []
  let world : Handoff.World :=
    { listenFd := 5, ptyFd := 6, childPid := 1, signals := (0, 0), locks := [], conns := [],
      ptyIn := [], login := false, asker := 0 }
  let packed (st : Linger.Session.State) : ByteArray := (Session.impl.pack st world).getD .empty
  let output (i : Nat) : List Event :=
    [.ptyOut (String.join ((List.range 200).map (s!"round {i}, line {·}\r\n"))).toUTF8.toList]
  let (channel, rounds, last) ←
    Worker.withChannel fun channel => do
        let mut rt ← Worker.runtime channel boot 0 0
        let mut rounds := 0
        while rt.packing.isNone && rounds < 1000 do
          rt ← Shell.Daemon.rebase (← Worker.turn rt (output rounds))
          rounds := rounds + 1
        for i in [0:3] do
          rt ← Worker.turn rt (output (rounds + i))
        if let some (packing, _) := rt.packing then
          discard <| IO.wait packing
        rt ← Shell.Daemon.rebase rt
        for i in [3:5] do
          rt ← Shell.Daemon.rebase (← Worker.turn rt (output (rounds + i)))
        return (channel, rounds, rt.st)
  let heard :=
    (← channel.said.get).foldl (fun kept word => (Session.holder.step kept (.said word)).1)
      (Session.holder.begin "" true (packed boot))
  let ended := (Session.holder.step heard (.died false)).1
  let start :=
    (Session.holder.step ended (.said (.here ""))).2.findSome? fun
      | .tell (.start start) => some start
      | _ => none
  let resumed := start.bind (Session.worker.resume Session.impl)
  let notes := (start.map (·.notes.length)).getD 0
  let anew := start.any (·.base != packed boot)
  let same := resumed.any fun r => packed r.st == packed last
  expect (0 < rounds && rounds < 1000 && anew && notes == 5 && same)
      s!"a worker that packed its session anew leaves the next one the very session it goes on with \
        (after {rounds} rounds: anew={anew}, {notes} notes since, the same={same})"

/-- A worker whose holder is gone, its channel closed, hears it in its next round, whether or not it
has a word to say: its loop then ends the session with it (`Rt.lost`) and spins on the channel no
more. The round comes once the channel tells that it closed: a program that another check starts at
that instant holds the holder's end too, until its exec. -/
private def unheld : IO Unit := do
  let (ours, theirs) ← socketPair
  let rt ←
    try
      close ours
      discard <| poll #[theirs] #[POLLIN] 30000
      let boot := Linger.Session.State.boot (Terminal.Vt.Vt.init 80 24) [] []
      let none' := Os.Shell.closedFd
      let rt ← Worker.runtime { chan := theirs, said := ← IO.mkRef #[] } boot none' none'
      let (rt, _) ← Shell.Daemon.pollRound rt (some 0)
      pure rt
    finally
      close theirs
  expect rt.lost "a worker whose holder is gone hears it in its next round, with no word to say"

/-- Pack a session whose one connection is owed `bytes` bytes, take it up again, and print how many
bytes it is owed then (`owedWhole`). -/
def takeOwed (bytes : String) : IO UInt32 := do
  let owed := List.replicate (bytes.toNat?.getD 0) 0x61
  let st := Linger.Session.State.boot (Terminal.Vt.Vt.init 80 24) [] []
  let world : Handoff.World :=
    { listenFd := 5, ptyFd := 6, childPid := 1, signals := (0, 0), locks := [],
      conns := [{ fd := 7, owed, closeBy := none }], ptyIn := [], login := false, asker := 0 }
  let some (_, back) := (Session.impl.pack st world).bind Session.impl.unpack | return 1
  for c in back.conns do
    IO.println (toString c.owed.length)
  return 0

/-- What a client is owed when its session's worker is replaced is taken up whole, however much it
is: a megabyte of it, on a stack of eight, by a process of its own, which a stack that overflows
ends (`takeOwed`). -/
private def owedWhole : IO Unit := do
  let taken ←
    IO.Process.output
        { cmd := "/bin/sh",
          args := #["-c", "ulimit -c 0; exec \"$0\" --take-owed 1000000", (← IO.appPath).toString],
          env := #[("LEAN_STACK_SIZE_KB", "8192")] }
  expect (taken.exitCode == 0 && taken.stdout == "1000000\n")
      s!"what a client is owed is taken up whole, however much it is \
        ({taken.exitCode}, {taken.stdout.quote}, {taken.stderr.quote})"

/-- The line a session shows in place of output it lost (`Hold.gapLine`). -/
def skipped : String :=
  (String.fromUTF8? (ByteArray.mk (Hold.gapLine.filter (0x20 ≤ ·)).toArray)).getD ""

/-- What a worker does with the items that waited as it began, told to it here in its holder's
place. It steps each in a round of its own, says before that round that it steps that item alone,
and admits no client until it stepped them all; it then takes the items that came later together.
Once three workers ended, each as it stepped the first alone, it passes that one over when it is
output, and shows the line that says so in its place; it passes over no other item, and never the
program's end. -/
private def stepsAlone (e : Env) : IO Unit := do
  let path := s!"{e.dir}/alone.sock"
  let listener ← unixListen path
  try
    setNonblock listener
    -- the words a worker says that takes up a session at whose first item `deaths` workers ended,
    -- how many clients it serves after each round, where one waits from the first, and what the
    -- session's screen then shows
    let served (deaths : Nat) (waited later : List Event) : IO (List String × List Nat × String) :=
      do
      let caller ← connectedOr "a client of the worker" (← unixConnect path)
      try
        let (channel, clients, shown) ←
          Worker.withChannel fun channel => do
              let boot := Linger.Session.State.boot (Terminal.Vt.Vt.init 80 24) [] []
              let start : Hold.Start :=
                { deaths, own := true, ended := false, discarded := false, owed := 0,
                  waiting := waited.length, base := .empty, notes := [] }
              let begun := (← Worker.runtime channel boot listener listener).hears (.start start)
              let mut rt := Worker.told begun (waited ++ later)
              let mut clients : List Nat := []
              for _ in [0:waited.length + 1] do
                rt ← Worker.oneRound rt
                clients := clients ++ [rt.conns.length]
              for c in rt.conns do
                close c.fd
              let screen := ByteArray.mk (Terminal.Render.screenText rt.st.vt).toArray
              return (channel, clients, (String.fromUTF8? screen).getD "")
        let said :=
          (← channel.said.get).toList.map fun
            | .alone => "alone"
            | .round r => s!"took {r.took}"
            | _ => "another word"
        return (said, clients, shown.trimAscii.toString)
      finally
        close caller
    let out (text : String) : Event := .ptyOut text.toUTF8.toList
    let first ← served 0 [out "a", out "b"] [out "c", out "d"]
    let third ← served 2 [out "a", out "b"] [out "c", out "d"]
    let fourth ← served 3 [out "a", out "b"] [out "c", out "d"]
    let ending ← served 3 [.stopped (.signaled 15)] []
    let each := (["alone", "took 1", "alone", "took 1", "took 2"], [0, 0, 1], "abcd")
    expect (first == each && third == each)
        s!"a worker steps each item that waited as it began alone, and says so before it does \
          ({first}; {third})"
    expect (fourth == (each.1, each.2.1, s!"{skipped}\nbcd"))
        s!"a worker passes over the output at which three workers ended, saying so in its place, \
          and nothing after it ({fourth})"
    expect (ending.1.take 2 == ["alone", "took 1"])
        s!"a worker passes over no ending of the program, whatever ended at it ({ending})"
  finally
    close listener

/-- Commands that wait at a worker which answers nobody, here a stopped one, until it is killed: the
next worker answers them, and does what each asked. -/
private def waitingCommands (e : Env) : IO Unit := do
  let name := "waiting"
  try
    let (startRc, _, _) ← e.cli #["start", name, "/bin/cat"]
    let some holder ← e.holderPid name | throw (IO.userError s!"no holder of '{name}'")
    -- run `args` while the session's worker is stopped, until it says that it waits, and then kill
    -- the worker: whether it said so, and its exit status
    let across (args : Array String) (says : String) : IO (Bool × Option UInt32 × String) := do
      let some stopped ← e.daemon name | return (false, none, "")
      let command ←
        try
          discard <| stopped.signal sigstop
          let command ← e.beside args
          discard <| command.says says
          pure command
        finally
          stopped.close
      let waited := has (← command.said.get) says
      let killed ← killWorker e holder
      let (code, said) ← command.finish s!"{args.toList} to end"
      return (waited && killed.isSome, code, said)
    let sizeSays := Linger.App.client.waitingSays name false
    let (sizeWaited, sizeRc, sizeSaid) ← across #["resize", name, "90", "25"] sizeSays
    let sized := (← e.info name "cols", ← e.info name "rows")
    expect (startRc == 0 && sizeWaited && sizeRc == some 0 && sized == (some "90", some "25"))
        s!"a resize that waits at a stopped worker resizes the session when that worker is killed \
          ({sizeRc}, {sized}; {sizeSaid.quote})"
    let killSays := (Linger.App.client.killSays name .held).getD ""
    let (killWaited, killRc, killSaid) ← across #["kill", name] killSays
    -- a kill is answered before the session's last writes are over
    discard <| await s!"the holder of {name} to end" (hasEnded holder)
    let record ← endOf e name
    expect
        (!killSays.isEmpty && killWaited && killRc == some 0 &&
          record == some (.ended (.signaled 1)))
        s!"a kill that waits at a stopped worker hangs the program up once when that worker is \
          killed ({killRc}, {repr record}; {killSaid.quote})"
  finally
    e.killAll #[name]

/-- A program that ends while its session has no worker to hear it, here since the worker is stopped
until it is killed: the next worker tells how it ended, to a `wait` that began before as well. -/
private def unheardEnd (e : Env) : IO Unit := do
  let name := "unheard"
  try
    let (startRc, _, _) ← e.cli #["start", name, "/bin/cat"]
    let some holder ← e.holderPid name | throw (IO.userError s!"no holder of '{name}'")
    let some program ← e.program name | throw (IO.userError s!"no program of '{name}'")
    let some worker ← e.daemon name | throw (IO.userError s!"no worker of '{name}'")
    let wait ← e.beside #["wait", name]
    try
      discard <| worker.signal sigstop
      discard <| program.signal sigkill
      -- its holder asks how it ended and leaves it unreaped
      let ended ← await "the program to have ended" (hasEnded program.pid)
      let killed ← killWorker e holder
      let (code, said) ← wait.finish s!"the wait for {name} to end"
      -- its daemon tells who waits how it ended, and then writes that down
      let written ←
        await s!"the end record of {name} to say how it ended" do
            return (← endOf e name) == some (.ended (.signaled 9))
      expect (startRc == 0 && ended && killed.isSome && code == some 137 && written)
          s!"a program that ended while its session's worker heard nothing ends the session, which \
            tells how ({code}, {repr (← endOf e name)}; {said.quote})"
    finally
      program.close
      worker.close
  finally
    e.killAll #[name]

/-- A worker killed while it saves the session, here as it waits to open the checkpoint's temporary
file, a FIFO nothing reads: the next worker saves the session at once, whole. -/
private def withinSave (e : Env) : IO Unit := do
  let name := "saving"
  let path := s!"{e.dir}/{name}.ckpt"
  let tmp := path ++ ".tmp"
  -- whether the checkpoint shows `text`
  let saved (text : String) : IO Bool := do
    let .ok bytes ← (IO.FS.readBinFile path).toBaseIO | return false
    return (Linger.Session.Checkpoint.loadBytes bytes).any fun ck =>
        hasText (ByteArray.mk (Terminal.Render.screenText ck.vt).toArray) text
  try
    let (startRc, _, _) ← e.cli #["start", name, "/bin/cat"]
    let first ← await s!"the first checkpoint of {name}" (System.FilePath.pathExists path)
    let some holder ← e.holderPid name | throw (IO.userError s!"no holder of '{name}'")
    discard <| await s!"{tmp} to be free" (return !(← System.FilePath.pathExists tmp))
    let made ← IO.Process.output { cmd := "mkfifo", args := #[tmp] }
    let (sendRc, _, _) ← e.cli #["send", name, "kept\n"]
    let shown ← e.awaitCapture name "kept"
    -- the last detach asks a save
    let client ← e.spawn #["attach", name]
    discard <| e.awaitClients name 1
    client.detach
    client.bye (sendDetach := false)
    let worker := (← e.daemonPid name).getD 0
    let reads := (← waitsInOpen worker).isSome
    let waits ←
      if reads then
        await s!"the worker of {name} to wait to open {tmp}"
            (return (← waitsInOpen worker) == some true)
      else
        pure false
    let before ← saved "kept"
    IO.FS.removeFile tmp
    let killed ← killWorker e holder
    let after ← await s!"the checkpoint of {name} to show what was sent" (saved "kept")
    expectMeasured (reads && waits)
        (startRc == 0 && first && made.exitCode == 0 && sendRc == 0 && shown && !before &&
          killed == some worker &&
          after)
        s!"a worker killed within a save leaves the checkpoint before it, and the next one saves \
          the session at once ({waits}, {before}, {killed}, {after})"
  finally
    e.killAll #[name]

/-- A worker killed within its session's last writes, after it told everyone who waited how the
session ended: the next one asks those writes again, so that the name keeps how the program ended
and the screen it left, and then is free. A FIFO that nothing reads, where the end record's write
opens its temporary file, holds the writes up until then; it is gone before the worker is. -/
private def withinEnding (e : Env) : IO Unit := do
  let name := "ending"
  let tmp := s!"{e.dir}/{name}.end.tmp"
  let script := "read -r line; echo \"left-$((6 * 7))\"; exit 3"
  try
    let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", script]
    let some holder ← e.holderPid name | throw (IO.userError s!"no holder of '{name}'")
    let made ←
      await s!"{tmp} to be a FIFO"
          (return (← IO.Process.output { cmd := "mkfifo", args := #[tmp] }).exitCode == 0)
    let (sendRc, _, _) ← e.cli #["send", name, "\n"]
    let (waitRc, _, _) ← e.cli #["wait", name]
    let before ← endOf e name
    IO.FS.removeFile tmp
    let killed ← killWorker e holder
    let free ← await s!"the holder of {name} to end" (hasEnded holder)
    let after ← endOf e name
    let left := has (← e.out #["capture", name]) "left-42"
    expect
        (startRc == 0 && made && sendRc == 0 && waitRc == 3 && before matches some (.running _) &&
          killed.isSome &&
          free &&
          after == some (.ended (.exited 3)) &&
          left)
        s!"a worker killed within its session's last writes leaves them to the next one, which \
          keeps how the program ended and the screen it left ({waitRc}, {repr before}, {killed}, \
          {free}, {repr after}, {left})"
  finally
    e.killAll #[name]

/-- A session that a stop signal ended while its program runs on, ignoring the hang-up, killed and
then left by its worker's end: the kill discarded what the ending kept, and the next worker, which
asks the ending's writes again, discards it as well, so that the name keeps nothing to resume once
the program has ended. The kill waits for the program with the next worker as well, and the person
leaves it before the program ends, so that what is left then is what the workers left. -/
private def discarded (e : Env) : IO Unit := do
  let name := "discarded"
  let path := s!"{e.dir}/{name}.ckpt"
  let script := "trap '' HUP TERM; echo up; exec sleep 600"
  try
    let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", script]
    let up ← e.awaitCapture name "up"
    let some served ← e.served name | throw (IO.userError s!"no daemon of '{name}'")
    let some program ← e.program name | throw (IO.userError s!"no program of '{name}'")
    try
      discard <| served.holder.signal 15
      let saved ←
        await s!"the session {name} to end saved, its checkpoint written"
            (return (← endOf e name) == some (.saved 15) && (← System.FilePath.pathExists path))
      let kill ← e.beside #["kill", name]
      let dropped ←
        await s!"the kill to discard what {name} left" (return !(← System.FilePath.pathExists path))
      let killed ← killWorker e served.holder.pid
      -- the next worker answers of the session as it ended
      let answered := has (← e.out #["capture", name]) "up"
      let next ← workerOf served.holder.pid
      let told ← kill.says (killWaits name)
      discard <| signalChild kill.child.pid 2
      let (killRc, killErr) ← kill.finish s!"the kill of {name} a person left to end"
      let runs ← program.alive
      discard <| program.signal sigkill
      let free ← await s!"the holder of {name} to end" (hasEnded served.holder.pid)
      let left ← System.FilePath.pathExists path
      let state ← e.field name "state"
      expect
          (startRc == 0 && up && saved && told && killRc == some (128 + 2) && dropped &&
            killed.isSome &&
            answered &&
            next.isSome &&
            next != killed &&
            runs &&
            free &&
            !left &&
            state != some "resumable")
          s!"a kill of a session that ended saved waits for its program across the workers that \
            follow, and discards it for them as well (told={told}, {killRc} {killErr.trimAscii}, \
            {killed}, {next}, {free}, {left}, {state})"
    finally
      program.close
      served.close
  finally
    e.killAll #[name]

/-- A worker gives the terminal its session's size as it starts, whatever size it has: here one the
program set, which its session does not show. -/
private def resized (e : Env) : IO Unit := do
  let name := "sized"
  let script :=
    "stty -echo; while read -r line; do if [ \"$line\" = set ]; then stty cols 99 rows 33; fi; " ++
      "echo \"$line: $(stty size)\"; done"
  try
    let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", script]
    let said (line : String) : IO (Option String) := do
      let (sendRc, _, _) ← e.cli #["send", name, line ++ "\n"]
      let shown ← e.awaitCapture name (line ++ ": ")
      let sizes :=
        (lines (← e.out #["capture", name])).filterMap fun row =>
          if row.startsWith (line ++ ": ") then some (row.drop (line.length + 2)).trimAscii.toString
          else none
      return if sendRc == 0 && shown then sizes.head? else none
    let first ← said "first"
    let set ← said "set"
    let some holder ← e.holderPid name | throw (IO.userError s!"no holder of '{name}'")
    let killed ← killWorker e holder
    let after ← said "after"
    expect (startRc == 0 && first.isSome && set == some "33 99" && killed.isSome && after == first)
        s!"a worker gives the terminal its session's size as it starts ({first}, {set}, {after})"
  finally
    e.killAll #[name]

/-- A holder killed, which leaves its worker with no program to serve: the worker saves the session,
which its name then keeps to resume, and ends, telling nobody how the session ended, so that `wait`
says that it knows none, and the program hears that its terminal closed. And a stop signal to the
holder ends the session saved, as one to its worker does, and `wait` says by which signal. -/
private def holderEnds (e : Env) : IO Unit := do
  let ended (name : String) (sig : UInt32) :
    IO (Bool × Bool × Bool × Option Linger.Session.Record × Option String × UInt32 × Bool) := do
    let (startRc, _, _) ← e.cli #["start", name, "/bin/cat"]
    let (sendRc, _, _) ← e.cli #["send", name, "kept\n"]
    let shown ← e.awaitCapture name "kept"
    let some served ← e.served name | throw (IO.userError s!"no daemon of '{name}'")
    let some program ← e.program name | throw (IO.userError s!"no program of '{name}'")
    try
      let sent ← served.holder.signal sig
      let gone ←
        await s!"the processes of {name} to end" do
            let live ←
              (served.holder :: served.worker.toList).filterM fun p =>
                  return (← p.alive) && !(← hasEnded p.pid)
            return live.isEmpty
      let hungUp ← await s!"the program of {name} to end" (return !(← program.alive))
      let record ← endOf e name
      let state ← e.field name "state"
      let (waitRc, _, _) ← e.cli #["wait", name]
      let (resumeRc, _, _) ← e.cli #["resume", name]
      let resumed := resumeRc == 0 && has (← e.out #["capture", name]) "kept"
      return (startRc == 0 && sendRc == 0 && shown && sent, gone, hungUp, record, state, waitRc,
          resumed)
    finally
      program.close
      served.close
      e.killAll #[name]
  let (began, gone, hungUp, record, state, waited, resumed) ← ended "orphaned" sigkill
  expect
      (began && gone && hungUp && record matches some (.running _) && state == some "resumable" &&
        waited == 125 &&
        resumed)
      s!"a session whose holder is killed is saved by its worker, which ends, and its program hears \
        that its terminal closed ({gone}, {hungUp}, {repr record}, {state}, wait {waited}, \
        {resumed})"
  let (began, gone, hungUp, record, state, waited, resumed) ← ended "stopped" 15
  expect
      (began && gone && hungUp && record == some (.saved 15) && state == some "resumable" &&
        waited == 143 &&
        resumed)
      s!"a stop signal to a session's holder ends the session saved ({gone}, {hungUp}, \
        {repr record}, {state}, wait {waited}, {resumed})"

/-! ## A worker that gets nowhere

A holder waits for its worker no longer than its wait says (`Hold.stallMs`, `no_worker_keeps`): for
one to say that it is here, for a round that takes what the program wrote, and for the round it asks
for as a client comes to the keyboard, or as whoever waits for the worker knocks there
(`Shell.Client.knock`). A stopped worker says nothing, so each check here stops the worker of a
session it started, or has a worker that says nothing more serve it, looks at what the holder does
about it, and then at what the session shows once another worker serves it. -/

/-- A file a session's program adds a byte to each time it writes, as a check looks at it: the
longest it stayed as it was from one look to a later one, which a check that a busy host held up
between two looks reads shorter than it was, never longer. -/
private structure Watch where
  /-- The file. -/
  path : String
  /-- Its size at the last look that saw it grow, and when that look was. -/
  seen : IO.Ref (Nat × Nat)
  /-- The longest it stayed as it was, in milliseconds. -/
  still : IO.Ref Nat

/-- How many bytes the file holds now, none while it is not there. -/
private def Watch.size (w : Watch) : IO Nat := do
  return ((← (System.FilePath.metadata w.path).toBaseIO).toOption.map (·.byteSize.toNat)).getD 0

/-- Begin to watch the file at `path`. -/
private def Watch.begin (path : String) : IO Watch := do
  let w : Watch := { path, seen := ← IO.mkRef (0, 0), still := ← IO.mkRef 0 }
  w.seen.set (← w.size, ← monotonicMs)
  return w

/-- Look at the file. -/
private def Watch.look (w : Watch) : IO Unit := do
  let now ← monotonicMs
  let size ← w.size
  let (was, since) ← w.seen.get
  if size != was then
    w.seen.set (size, now)
  else
    w.still.modify (max · (now - since))

/-- Wait for a session's holder to end `worker`, a worker of its that gets nowhere, for as long as
a holder waits for one (`Hold.stallMs`) and then the hang guard, doing `look` at each look: whether
it ended, and how many milliseconds after `since`. -/
private def stalledOut (worker : Pin) (since : Nat) (look : IO Unit := pure ()) : IO (Bool × Nat) :=
  do
  let ended ←
    await s!"a holder to end its worker {worker.pid}, which gets nowhere" (ms :=
        Hold.stallMs + hangMs) do
        look
        return !(← worker.alive) || (← hasEnded worker.pid)
  return (ended, (← monotonicMs) - since)

/-- Wait for the holder `holder` of the session `name` to have a worker other than `old`, doing
`look` at each look. -/
private def another (name : String) (holder old : UInt32) (look : IO Unit := pure ()) : IO Bool :=
  await s!"{name} to have another worker" do
    look
    return (← workerNow holder).any (· != old)

/-- How long the program of a session whose worker gets nowhere may be seen to write nothing, in
milliseconds: twice as long as a holder leaves a program's output unread at once (`Hold.heldMs`),
which is all that a worker may cost a program. -/
private def pauseMs : Nat := 2 * Hold.heldMs

/-- A worker stopped while its session's program writes ten times a second, each time more than a
terminal no one reads takes from two such writes, sequences that show nothing and then a line, with
a client attached when `attached` and with none otherwise: the holder, which awaits a round that
takes what the program wrote, ends that worker once it waited for it as long as it does
(`Hold.stallMs`), and the session's log says so. The program wrote on all the while, which it could
only as fast as the holder read it, and the worker after that one shows what it wrote meanwhile and
since, to the client that was attached as well, which it serves again. A play in which a busy host
alone held the program up is played again (`inTime`). -/
private def stalledWriting (e : Env) (attached : Bool) : IO Unit :=
  inTime fun play tell => do
    let name := s!"{if attached then "stalled-attached" else "stalled-alone"}{play}"
    let ticks := s!"{e.dir}/{name}.ticks"
    let script :=
      "s='\\033[m'; for k in 1 2 3 4 5 6 7 8 9 10 11 12; do s=\"$s$s\"; done; i=0; " ++
        s!"while [ -d {shellQuote e.dir} ]; do i=$((i + 1)); printf . >> {shellQuote ticks}; " ++
        "printf \"$s\"; echo \"tick $i\"; sleep 0.1; done"
    let whom := if attached then "with a client attached" else "with no client"
    try
      let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", script]
      let up ← e.awaitCapture name "tick 2"
      let client ←
        if attached then
          some <$> e.spawn #["attach", name]
        else
          pure none
      try
        let listed ←
          if attached then
            e.awaitClients name 1
          else
            pure true
        let some served ← e.served name | throw (IO.userError s!"no daemon of '{name}'")
        try
          let some worker := served.worker | throw (IO.userError s!"no worker of '{name}'")
          let watch ← Watch.begin ticks
          let held :=
            (← worker.signal sigstop) &&
              (← await s!"the worker of {name} to stop" (stopped worker.pid))
          let began ← watch.size
          let (ended, lasted) ← stalledOut worker (← monotonicMs) watch.look
          let wrote ← watch.size
          -- a worker its holder did not end fails the check, and the rest is of the one after it
          unless ended do
            discard <| killWorker e served.holder.pid
          let next ← another name served.holder.pid worker.pid watch.look
          -- a line the program wrote while the worker was stopped, and one it writes after it
          let (amid, later) := (began + 3, wrote + 5)
          let shown ←
            await s!"a capture of {name} to show the ticks {amid} and {later}" do
                watch.look
                let rows :=
                  (lines (← e.out #["capture", "--history", name])).map (·.trimAscii.toString)
                return rows.contains s!"tick {amid}" && rows.contains s!"tick {later}"
          watch.look
          let still ← watch.still.get
          let (seen, back, code) ←
            match client with
            | none =>
              pure (true, true, 0)
            | some client =>
              let seen ← client.awaitNeedle s!"tick {later}"
              let back ← e.awaitClients name 1
              client.detach
              pure (seen, back, ← client.awaitExit s!"the attach of {name} to exit")
          let told := has (← e.log name) (Shell.Daemon.silentLine Hold.stallMs)
          let stalled :=
            startRc == 0 && up && listed && held && ended && Hold.stallMs / 2 ≤ lasted && told
          let served' := next && shown && seen && back && code == 0
          tell (still ≤ pauseMs) (stalled && began + 3 < wrote && served') fun _ => do
              expect stalled
                  s!"a holder ends a worker that takes nothing of what the program writes, {whom}, \
                    once it waited for it as long as it does, and the session's log says so \
                    (stopped={held}, ended={ended} after {lasted} ms, told={told})"
              expect (began + 3 < wrote && still ≤ pauseMs)
                  s!"the program of a session whose worker gets nowhere, {whom}, writes on all \
                    the while, as fast as its holder reads it ({wrote - began} lines meanwhile, \
                    none for {still} ms at most)"
              expect served'
                  s!"the worker after one that got nowhere, {whom}, shows what the program wrote \
                    meanwhile and since, to a client that was attached as well (another={next}, \
                    the lines {amid} and {later} shown={shown}, to the client={seen}, \
                    listed={back}, exit {code})"
        finally
          if let some worker := served.worker then
            discard <| worker.signal sigcont
          served.close
      finally
        if let some client := client then
          client.bye
    finally
      e.killAll #[name]

/-- Who comes to a session whose worker is stopped and whose program writes nothing
(`stalledQuiet`). -/
private inductive Comer where
  /-- An attach, whose line to the keyboard has the holder ask its worker for a round as it opens. -/
  | attach
  /-- A read-only attach, which opens no line. -/
  | viewer
  /-- A capture. -/
  | capture
  /-- A wait. -/
  | wait
  /-- A kill. -/
  | kill
  deriving BEq

/-- Who comes, in a session's name. -/
private def Comer.slug : Comer → String
  | .attach => "attach"
  | .viewer => "viewer"
  | .capture => "capture"
  | .wait => "wait"
  | .kill => "kill"

/-- Who comes, in a check's words. -/
private def Comer.words : Comer → String
  | .attach => "an attach"
  | .viewer => "a read-only attach"
  | .capture => "a capture"
  | .wait => "a wait"
  | .kill => "a kill"

/-- The command of who comes to the session `name`. -/
private def Comer.args (who : Comer) (name : String) : Array String :=
  match who with
  | .attach => #["attach", name]
  | .viewer => #["attach", "--read-only", name]
  | .capture => #["capture", name]
  | .wait => #["wait", name]
  | .kill => #["kill", name]

/-- How long after it came the holder of its session asks its worker for a round, in milliseconds:
none for an attach, whose line opens at once, and as long as anyone else waits before its first
knock (`Session.process.knocks`). -/
private def Comer.asksMs : Comer → Nat
  | .attach => 0
  | _ => Session.process.knocks 0

/-- How long after its holder asked a stopped worker for a round whoever came may be answered, in
milliseconds: as long as a holder waits for a worker (`Hold.stallMs`) and half as long again, for
the next worker's start and its answer. -/
private def answerMs : Nat := Hold.stallMs + Hold.stallMs / 2

/-- A worker stopped in a session whose program writes nothing more: the holder awaits nothing of
it, and so finds nothing, until someone comes (`who`): an attach, whose line to the keyboard has it
ask that worker for a round as it opens (`Hold.nudge`), or a read-only attach, a capture, a wait or
a kill, each of which knocks there once it has waited for the worker as long as it does before its
first knock (`Shell.Client.knock`). The holder ends the worker once it waited for that round as
long as it does (`Hold.stallMs`), and no sooner, and the worker after that one answers whoever came,
within `answerMs` of the round asked: it shows an attach the screen, and a capture, tells a wait how
the program ended, which the check kills then, and ends the session for a kill, as the session's end
record then says, the one sign of that worker, which ends with its session. A play that a busy host
alone made late is played again (`inTime`). -/
private def stalledQuiet (e : Env) (who : Comer) : IO Unit :=
  inTime fun play tell => do
    let name := s!"quiet-{who.slug}{play}"
    try
      let script := "echo \"quiet-$((6 * 7))\"; exec sleep 600"
      let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", script]
      let up ← e.awaitCapture name "quiet-42"
      let some served ← e.served name | throw (IO.userError s!"no daemon of '{name}'")
      let program ← e.program name
      try
        let some worker := served.worker | throw (IO.userError s!"no worker of '{name}'")
        -- from before the stop: nothing asked of the worker since then is answered
        let since ← monotonicMs
        let held :=
          (← worker.signal sigstop) &&
            (← await s!"the worker of {name} to stop" (stopped worker.pid))
        let came ← monotonicMs
        let client ←
          match who with
          | .attach | .viewer =>
            some <$> e.spawn (who.args name)
          | _ =>
            pure none
        try
          let asked ←
            if client.isSome then
              pure none
            else
              some <$>
                  IO.asTask (prio := .dedicated) do
                    let got ← e.cliTimeout (who.args name) (Hold.stallMs + 2 * hangMs)
                    return (got, (← monotonicMs) - came)
          let (ended, lasted) ← stalledOut worker since
          -- a worker its holder did not end fails the check, and the rest is of the one after it
          unless ended do
            discard <| killWorker e served.holder.pid
          -- the worker that takes a kill ends with its session, before a look need have seen it
          let next ←
            if who == .kill then
              pure true
            else
              another name served.holder.pid worker.pid
          let (found, answered, how) ←
            match client, asked with
            | some client, _ =>
              let shown ← client.awaitNeedle "quiet-42"
              let answered := (← monotonicMs) - came
              let listed ← e.awaitClients name 1
              client.detach
              let code ← client.awaitExit s!"{who.words} of {name} to exit"
              pure
                  (shown && listed && code == 0, answered,
                    s!"shown={shown}, listed={listed}, exit {code}")
            | none, some asked =>
              -- a wait is told how the program ended, which nothing but the check ends
              if who == .wait then
                if let some program := program then
                  discard <| program.signal sigkill
              let (got, answered) ← IO.ofExcept (← IO.wait asked)
              let record ←
                if who == .kill then
                  discard <| await s!"the holder of {name} to end" (hasEnded served.holder.pid)
                  endOf e name
                else
                  pure none
              let found :=
                match who, got with
                | .capture, some (code, out, _) => code == 0 && has out "quiet-42"
                | .wait, some (code, _, _) => code == 137
                | .kill, some (code, _, _) => code == 0 && record == some (.ended (.signaled 1))
                | _, _ => false
              let said := ((got.map (·.2.2)).getD "").trimAscii.toString
              pure
                  (found, answered,
                    s!"exit {got.map (·.1)}, {said.quote}, its end record {repr record}")
            | none, none =>
              pure (false, 0, "nobody came")
          let told := has (← e.log name) (Shell.Daemon.silentLine Hold.stallMs)
          let stalled := startRc == 0 && up && held && ended && Hold.stallMs ≤ lasted && told
          let soon := answered ≤ who.asksMs + answerMs
          tell soon (stalled && next && found) fun _ => do
              expect stalled
                  s!"a holder ends a stopped worker of a session whose program writes nothing \
                    once {who.words} came and it waited for the round it asked as long as it \
                    does, and no sooner, and the session's log says so (stopped={held}, \
                    ended={ended} {lasted} ms after it stopped, told={told})"
              expect (next && found && soon)
                  s!"the worker after one that answered nothing answers {who.words} that came \
                    meanwhile, within {(who.asksMs + answerMs) / 1000} s of its coming \
                    (another={if who == .kill then "as its end record says" else toString next}, \
                    {answered} ms, {how})"
        finally
          if let some client := client then
            client.bye
      finally
        if let some program := program then
          program.close
        if let some worker := served.worker then
          discard <| worker.signal sigcont
        served.close
    finally
      e.killAll #[name]

/-- A worker that says nothing more once it took the program's end, having told nobody of it
(`muteWorker`), which an upgrade makes the session's: the holder, which awaits nothing more of it,
finds nothing until whoever waits for the session's end knocks at the keyboard
(`Shell.Client.knock`), a wait that was there before the worker or, with `attached`, a client that
was attached, whose line the holder closed as the program ended. The holder then asks the worker
for a round and ends it once it waited for that round as long as it does (`Hold.stallMs`), as the
session's log says, and the worker after it tells how the session ended: the wait exits with the
program's status, and the attached client says how the session ended and exits as an attach does
then. -/
private def mutedEnd (e : Env) (attached : Bool) : IO Unit := do
  let name := if attached then "muted-attached" else "muted-waited"
  let target := s!"{e.dir}/{name}-linger"
  let ran := s!"{e.dir}/{name}.ran"
  let muted := s!"{e.dir}/{name}.muted"
  let go := s!"{e.dir}/{name}.go"
  let suites := (← IO.appPath).toString
  let whom := if attached then "an attached client" else "a wait that was there"
  let asking ← IO.mkRef (none : Option UInt32)
  let pinned ← IO.mkRef (none : Option Pin)
  try
    -- the image's first worker says nothing more once it took the end, and each after it is linger's
    writeProgram target
        ("#!/bin/bash\ncase \" $* \" in\n" ++
          s!"*' __work '*) if [ ! -e {shellQuote ran} ]; then : > {shellQuote ran}; " ++
          s!"exec {shellQuote suites} --mute-worker {shellQuote muted} \"$0\" \"$@\"; fi ;;\n" ++
          s!"esac\nexec {shellQuote e.bin} \"$@\"\n")
    let script := s!"echo up; {untilExists e.dir go}; exit 3"
    let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", script]
    let up ← e.awaitCapture name "up"
    let some served ← e.served name | throw (IO.userError s!"no daemon of '{name}'")
    served.holder.close
    let some daemon := served.worker | throw (IO.userError s!"no worker of '{name}'")
    pinned.set (some daemon)
    let worker := daemon.pid
    let sockets ← socketsHeld worker
    let wait ←
      if attached then
        pure none
      else
        some <$> e.beside #["wait", name]
    let client ←
      if attached then
        some <$> e.spawn #["attach", name]
      else
        pure none
    try
      -- whoever waits is the worker's before the upgrade: a client it lists, a wait it holds
      let there ←
        if attached then
          e.awaitClients name 1
        else
          await s!"the worker of {name} to hold a wait"
              (return (← socketsHeld worker).all fun held => sockets.all (· < held))
      let fd ← connectedOr s!"an upgrade of '{name}'" (← unixConnect s!"{e.dir}/{name}.sock")
      asking.set (some fd)
      writeAll fd (ByteArray.mk (Session.Wire.encode (.upgrade target.toUTF8.toList)).toArray)
      let upgraded ← awaitPath ran
      IO.FS.writeFile go ""
      let took ← awaitPath muted
      let since ← monotonicMs
      let (heard, how) ←
        match wait, client with
        | some wait, _ =>
          let (code, said) ← wait.finish s!"the wait for {name} to end"
          pure (code == some 3, s!"exit {code}, {said.trimAscii.toString.quote}")
        | none, some client =>
          let says := Linger.App.Api.endSays name (.ended (.program (.exited 3)))
          let told ← client.awaitNeedle says (ms := Hold.stallMs + hangMs)
          let code ← client.awaitExit s!"the attach of {name} to exit"
          let want :=
            Linger.App.cli.code
              (Linger.App.cli.answer
                (Linger.App.client.attachFound (.ended (.program (.exited 3)))))
          pure (told && code == want.toUInt64.toInt64, s!"told={told}, exit {code}")
        | none, none =>
          pure (false, "nobody waited")
      let lasted := (← monotonicMs) - since
      let silent := has (← e.log name) (Shell.Daemon.silentLine Hold.stallMs)
      expect (startRc == 0 && up && there && upgraded && took && heard && silent)
          s!"a session whose worker took its program's end and says nothing more tells {whom} how \
            it ended, once that knocked and the holder ended the worker (there={there}, \
            upgraded={upgraded}, took the end={took}, {how}, {lasted} ms after the worker took \
            the end, the log says so={silent})"
    finally
      if let some client := client then
        client.bye
      if let some wait := wait then
        reapOrKill wait.child 0
  finally
    if let some fd← asking.get then
      close fd
    -- a worker that says nothing more, which no holder ended, would keep its session's end waiting
    if let some daemon← pinned.get then
      discard <| daemon.signal sigkill
      daemon.close
    e.killAll #[name]

/-- A worker that is well is never ended, whatever comes to the keyboard and however long its
session is idle: first a line to the keyboard on which nothing is typed, held for longer than the
holder waits for a worker (`Hold.stallMs`), of which the worker hears only that its holder asks for
a round as it opens (`Hold.nudge`), which it answers with a round that did nothing, and nothing else
happens meanwhile; and then clients that attach, type a line that the program writes back, and
leave, one after another, for as long again. The same worker serves the session at the end, and the
session's log tells of none that got nowhere. The session is in a state directory of its own
(`Env.apart`): a listing of another check's asks every daemon of its directory, and the round a
worker says of that connection would answer its holder as well. -/
private def healthy (e : Env) : IO Unit := do
  let name := "healthy"
  let e ← e.apart "well"
  try
    let (startRc, _, _) ← e.cli #["start", name, "/bin/cat"]
    let some served ← e.served name | throw (IO.userError s!"no daemon of '{name}'")
    try
      let some worker := served.worker | throw (IO.userError s!"no worker of '{name}'")
      let gone : IO Bool := return !(← worker.alive) || (← hasEnded worker.pid)
      let line ← e.line name
      let asked ←
        try
          pure !(← waitFor (Hold.stallMs * 3 / 2) gone)
        finally
          close line
      let mut came := 0
      let mut each := true
      let leave := (← monotonicMs) + Hold.stallMs * 3 / 2
      while (← monotonicMs) < leave do
        let client ← e.spawn #["attach", name]
        try
          let listed ← e.awaitClients name 1
          client.type s!"line-{came}\n"
          let back ← client.awaitNeedle s!"line-{came}"
          let stays := !(← waitFor Hold.heldMs gone)
          client.detach
          let code ← client.awaitExit s!"an attach of {name} to exit"
          each := each && listed && back && stays && code == 0
        finally
          client.bye
        came := came + 1
      let same := !(← gone) && (← workerNow served.holder.pid) == some worker.pid
      let quiet := !has (← e.log name) (Shell.Daemon.silentLine Hold.stallMs)
      expect (startRc == 0 && asked && each && 1 < came && same && quiet)
          s!"a holder ends no worker that is well, over three times as long as it waits for one, \
            with a line to the keyboard open on which nothing is typed and with clients that come, \
            type a line the program writes back and go (kept while asked={asked}, {came} clients, \
            each served={each}, the same worker={same}, no line of one that got nowhere={quiet})"
    finally
      served.close
  finally
    e.killAll #[name]

/-- The peak resident set of the process `pid`, in KiB, as Linux's `/proc` tells it (`VmHWM`), which
`Env.daemonPeakKb` reads of a session's worker: none where it tells none. -/
private def peakKb (pid : UInt32) : IO (Option Nat) := do
  let .ok status ← (IO.FS.readFile s!"/proc/{pid}/status").toBaseIO | return none
  return (procField status "VmHWM").bind fun kb => (kb.splitOn " ").head?.bind (·.toNat?)

/-- How many bytes the flood's program writes before its marker: eight times what a holder keeps
for a late worker (`Hold.lateAhead`), so that a holder that kept them all would grow by more than
one that sheds the oldest may (`floodKb`). -/
private def floodBytes : Nat := 8 * Hold.lateAhead

/-- How much the peak resident set of a holder may grow across a flood, in KiB: six times what it
keeps for a late worker (`Hold.lateAhead`), and less than the flood writes (`floodBytes`). A holder
grew by four times what it keeps, 16 to 17 MiB, across a flood of eight times as much and across
one of sixteen (2026-12): what it keeps, the words it tells the next worker of it, and what its
allocator holds of the reads it shed. -/
private def floodKb : Nat := 6 * Hold.lateAhead / 1024

/-- A worker stopped while the program writes more than a holder keeps for a late worker
(`floodBytes`), of sequences that show nothing, and then a marker, the last thing it writes: the
holder sheds the oldest of what it keeps and never the newest (`newest_kept`), and ends the worker
once it waited for it as long as it does (`Hold.stallMs`), so that the session then shows the line
that says output was lost and, after it, the marker, to a client that comes then as well; and the
holder grew by no more than `floodKb` meanwhile. With `unstartable`, the holder can start no worker
for a while after that one, its limit of processes lowered (`lowerNproc`), as its log says, and the
session shows the same once one starts; a host without `prlimit` measures none of it
(`expectMeasured`). A flood that a busy host lets end only after the holder ended the worker is
played again (`inTime`). -/
private def flooded (e : Env) (unstartable : Bool) : IO Unit := do
  let whom :=
    if unstartable then "with no worker able to start for a while after it"
    else "with the next able to start at once"
  let whatEnded :=
    s!"a holder ends a stopped worker whose program writes more than it keeps for a late one, \
      {whom}, and the session's log says so"
  let whatShown :=
    s!"a session whose holder ended a worker that got nowhere, {whom}, shows where it lost output \
      and then what its program wrote last, to a client that comes then as well"
  let whatKept :=
    s!"a holder whose worker gets nowhere, {whom}, keeps no more of a flood than it does for a \
      late worker"
  if unstartable && !(← System.FilePath.pathExists prlimitPath) then
    for what in [whatEnded, whatShown, whatKept] do
      expectMeasured false true what
    return
  inTime fun play tell => do
      let name := s!"{if unstartable then "flooded-unstarted" else "flooded"}{play}"
      let go := s!"{e.dir}/{name}.go"
      let done := s!"{e.dir}/{name}.done"
      let script :=
        s!"echo up; {untilExists e.dir go}; s='\\033[m'; " ++
          "for k in 1 2 3 4 5 6 7 8 9 10; do s=\"$s$s\"; done; i=0; " ++
          s!"while [ \"$i\" -lt {floodBytes / 3072 + 1} ]; do i=$((i + 1)); printf \"$s\"; done; " ++
          s!"echo \"marker-$((6 * 7))\"; : > {shellQuote done}; exec sleep 600"
      try
        let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", script]
        let up ← e.awaitCapture name "up"
        let some served ← e.served name | throw (IO.userError s!"no daemon of '{name}'")
        let limits ← IO.mkRef (none : Option (String × String))
        try
          let some worker := served.worker | throw (IO.userError s!"no worker of '{name}'")
          let before ← peakKb served.holder.pid
          let held :=
            (← worker.signal sigstop) &&
              (← await s!"the worker of {name} to stop" (stopped worker.pid))
          if unstartable then
            limits.set (← lowerNproc served.holder.pid)
          let lowered := !unstartable || (← limits.get).isSome
          let since ← monotonicMs
          let floodMs ← IO.mkRef (none : Option Nat)
          IO.FS.writeFile go ""
          let (ended, lasted) ←
            stalledOut worker since do
                if (← floodMs.get).isNone && (← System.FilePath.pathExists done) then
                  floodMs.set (some ((← monotonicMs) - since))
          -- the program wrote all of it, its marker last, while the stopped worker was there still
          let soon := (← floodMs.get).isSome
          -- a worker its holder did not end fails the check, and the rest is of the one after it
          unless ended do
            discard <| killWorker e served.holder.pid
          let told := has (← e.log name) (Shell.Daemon.silentLine Hold.stallMs)
          let unstarted ←
            if unstartable then
              let why := "its worker could not start: "
              let said ← await s!"the log of {name} to say {why}" (return has (← e.log name) why)
              let none' :=
                !(←
                    waitFor (2 * Linger.Session.Failures.napCapMs)
                        (return (← workerNow served.holder.pid).isSome))
              pure (said && none')
            else
              pure true
          if let some (soft, hard)← limits.get then
            discard <| setNproc served.holder.pid soft hard
          let next ← another name served.holder.pid worker.pid
          let shown ← e.awaitCapture name "marker-42"
          let rows := (lines (← e.out #["capture", name])).map (·.trimAscii.toString)
          let lostAt := rows.findIdx? (· == skipped)
          let lastAt := rows.findIdx? (has · "marker-42")
          let inOrder :=
            match lostAt, lastAt with
            | some lost, some last => lost < last
            | _, _ => false
          -- a client that comes then sees the same: the line, and after it the marker
          let marker := "marker-42".toUTF8.toList
          let client ← e.spawn #["attach", name]
          let (seen, code) ←
            try
              let got ← IO.mkRef ByteArray.empty
              let came ←
                client.awaitText got (hasBytes · marker) (what :=
                    s!"a client of {name} to see the marker")
              let bytes ← got.get
              let first :=
                match findBytes bytes skipped.toUTF8.toList, findBytes bytes marker with
                | some lost, some last => lost < last
                | _, _ => false
              client.detach
              pure (came && first, ← client.awaitExit s!"the attach of {name} to exit")
            finally
              client.bye
          let after ← peakKb served.holder.pid
          let grew := (after.getD 0) - (before.getD 0)
          let stalled := startRc == 0 && up && held && lowered && ended && told
          let shows := soon && unstarted && next && shown && inOrder && seen && code == 0
          tell soon (stalled && shows && grew ≤ floodKb) fun _ => do
              expect stalled
                  s!"{whatEnded} (stopped={held}, limited={lowered}, ended={ended} after {lasted} \
                  ms, told={told})"
              expect shows
                  s!"{whatShown} (the flood took {← floodMs.get} ms, none could start={unstarted}, \
                  another={next}, the marker shown={shown}, the line at row {lostAt} and the \
                  marker at row {lastAt}, to the client={seen}, exit {code})"
              expectMeasured (before.isSome && after.isSome) (grew ≤ floodKb)
                  s!"{whatKept} (its peak resident set grew by {grew} KiB of {floodKb} at most, \
                  from {before} to {after}, across {floodBytes / 1024} KiB)"
        finally
          if let some (soft, hard)← limits.get then
            discard <| setNproc served.holder.pid soft hard
          if let some worker := served.worker then
            discard <| worker.signal sigcont
          served.close
      finally
        e.killAll #[name]

/-- How long after the start of the worker that follows one stopped through a flood of small writes
a capture may take, in milliseconds (`floodedSmall`). That worker steps alone each item that waited
as it began, and a holder keeps no more of them for it than `Hold.lateAhead` holds of the least an
item weighs (`Hold.leastItem`): a capture was answered 217 ms after such a worker's start, and 9037
ms after the start of one whose holder counted the items' bytes and so kept them all (2026-12). -/
private def smallAnswerMs : Nat := 5000

/-- A worker stopped while the program writes a byte at a time, bytes that show nothing, for as long
as that worker is there, and then a marker: the holder, which reads each byte or few as an item of
its own, keeps for a late worker what `Hold.lateAhead` holds of them by weight (`Hold.weight`), and
ends the worker once it waited for it as long as it does (`Hold.stallMs`), as the session's log
says. The worker after that one answers a capture within `smallAnswerMs` of its start, and the
session then shows the line that says output was lost and, after it, the marker. A play that a busy
host alone made late is played again (`inTime`). -/
private def floodedSmall (e : Env) : IO Unit :=
  inTime fun play tell => do
    let name := s!"flooded-small{play}"
    -- the program writes while this file is there, so that it ends with the suite's directory
    let go := s!"{e.dir}/{name}.go"
    let script :=
      s!"echo up; {untilExists e.dir go}; while [ -e {go} ]; do printf '\\000'; done; " ++
        "echo \"marker-$((6 * 7))\"; exec sleep 600"
    try
      let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", script]
      let up ← e.awaitCapture name "up"
      let some served ← e.served name | throw (IO.userError s!"no daemon of '{name}'")
      try
        let some worker := served.worker | throw (IO.userError s!"no worker of '{name}'")
        let held :=
          (← worker.signal sigstop) &&
            (← await s!"the worker of {name} to stop" (stopped worker.pid))
        let since ← monotonicMs
        IO.FS.writeFile go ""
        let (ended, lasted) ← stalledOut worker since
        -- a worker its holder did not end fails the check, and the rest is of the one after it
        unless ended do
          discard <| killWorker e served.holder.pid
        IO.FS.removeFile go
        let told := has (← e.log name) (Shell.Daemon.silentLine Hold.stallMs)
        let next ← another name served.holder.pid worker.pid
        let began ← monotonicMs
        let got ← e.cliTimeout #["capture", name]
        let answered := (← monotonicMs) - began
        let shown ← e.awaitCapture name "marker-42"
        let rows := (lines (← e.out #["capture", name])).map (·.trimAscii.toString)
        let lostAt := rows.findIdx? (· == skipped)
        let lastAt := rows.findIdx? (has · "marker-42")
        let inOrder :=
          match lostAt, lastAt with
          | some lost, some last => lost < last
          | _, _ => false
        let stalled := startRc == 0 && up && held && ended && told
        let shows := next && got.map (·.1) == some 0 && shown && inOrder
        tell (answered ≤ smallAnswerMs) (stalled && shows) fun soon => do
            expect stalled
                s!"a holder ends a stopped worker whose program writes a byte at a time all the \
                  while, and the session's log says so (stopped={held}, ended={ended} after \
                  {lasted} ms, told={told})"
            expect (shows && soon)
                s!"the worker after one stopped through a flood of small writes answers a capture \
                  within {smallAnswerMs / 1000} s of its start, and the session shows where it \
                  lost output and then what its program wrote last (another={next}, the capture \
                  exit {got.map (·.1)} after {answered} ms, the marker shown={shown}, the line at \
                  row {lostAt} and the marker at row {lastAt})"
      finally
        discard <| (IO.FS.removeFile go).toBaseIO
        if let some worker := served.worker then
          discard <| worker.signal sigcont
        served.close
    finally
      e.killAll #[name]

/-- A worker, run with the words `args` as an image at the path `exe`, that says that it is here,
hears where it starts, says one round in which it did nothing, and ends 1200 ms later
(`briefImage`). -/
def briefWorker (exe : String) (args : List String) : IO UInt32 := do
  let some (_, chan, _) := Session.talk.begun (args.dropWhile (· != "__work")) | return 2
  let chan := UInt32.ofNat chan
  let say (word : Hold.Said) : IO Unit := do
    for chunk in Session.talk.say word do
      writeAll chan chunk
  say (.here exe)
  let mut part := ByteArray.empty
  repeat
    let some bytes ← read chan 65536 | return 1
    let some (told, rest) := Session.talk.told (part ++ bytes) | return 1
    if told.any (· matches .start _) then
      break
    part := rest
  say (.round {})
  -- the time from its start is what the holder reads of it, so the check waits it out
  IO.sleep 1200
  return 0

/-- A worker, run with the words `args` as an image at the path `exe`, that serves no client: it
says that it is here, hears where it starts, says a round of each item its holder tells it, with the
item's note, and of each round its holder asks (`Hold.nudge`), until it took the program's end, when
it makes the file at `muted` and says nothing more, as a worker that hangs then (`mutedEnd`). It
ends once its holder's end of its channel closes. -/
def muteWorker (muted exe : String) (args : List String) : IO UInt32 := do
  let some (_, chan, _) := Session.talk.begun (args.dropWhile (· != "__work")) | return 2
  let chan := UInt32.ofNat chan
  let say (word : Hold.Said) : IO Unit := do
    for chunk in Session.talk.say word do
      writeAll chan chunk
  say (.here exe)
  let mut part := ByteArray.empty
  let mut mute := false
  repeat
    let some bytes ← read chan 65536 | return 0
    let some (told, rest) := Session.talk.told (part ++ bytes) | return 1
    part := rest
    for word in told do
      if mute then
        break
      match word with
      | .start _ =>
        say (.round {})
      | .item note =>
        say (.round { took := 1, note })
        if ((Session.eventNotes.events note).getD []).any Hold.isEnd then
          IO.FS.writeFile muted ""
          mute := true
      | .took 0 =>
        say (.round {})
      | _ =>
        pure ()
  return 0

/-- The checks of a session whose worker or holder ends at an instant they choose. -/
def run : IO UInt32 :=
  Env.suite "crash" fun e => do
    together
        [storm e, sent e, within e, removedBinary e, briefImage e, failedExec e, stepsAlone e,
          aborted e, packsAnew, unheld, owedWhole, waitingCommands e, unheardEnd e, withinSave e,
          withinEnding e, discarded e, resized e, holderEnds e, stalledWriting e true,
          stalledWriting e false, stalledQuiet e .attach, stalledQuiet e .viewer,
          stalledQuiet e .capture, stalledQuiet e .wait, stalledQuiet e .kill, mutedEnd e false,
          mutedEnd e true, healthy e, flooded e false, flooded e true, floodedSmall e]

end Linger.Session.Suites.Crash
