module

public import Verify.Harness
import Linger.App.CoreCode.Cli
import Linger.App.CoreCode.Client
import Linger.App.WorldCode.Api
import Linger.Session.CoreCode.Checkpoint
import Linger.Session.CoreCode.Hold
import Linger.Session.CoreCode.Process
public import Linger.Session.CoreCode.Machine -- shake: keep
import Linger.Session.Suites.Upgrade
import Linger.Session.Suites.Worker
import Linger.Session.WorldCode.Daemon.Hold

public section

namespace Linger.Session.Suites.Crash

open Verify.Harness
open Os.Shell

private def sigabrt : UInt32 := 6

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

private def unreaped (parent : UInt32) : IO Nat := do
  let out ← IO.Process.output { cmd := "ps", args := #["-A", "-o", "ppid=", "-o", "stat="] }
  return ((lines out.stdout).filter fun line =>
        match (line.splitOn " ").filter (· != "") with
        | [ppid, stat] => ppid == toString parent && stat.startsWith "Z"
        | _ => false).length

private def endOf (e : Env) (name : String) : IO (Option Linger.Session.Record) := do
  return ((← (IO.FS.readBinFile s!"{e.dir}/{name}.end").toBaseIO).toOption.map (·.toList)).bind
      Linger.Session.Record.decode

private def numbers (text : String) : List Nat :=
  (lines text).filterMap (·.trimAscii.toString.toNat?)

private def stormLines : Nat := 3000

private def stormKills : Nat := 8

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

private def sent (e : Env) : IO Unit := do
  let name := "sent"
  let typed := s!"{e.dir}/{name}.typed"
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
    let told ←
      if outlives then
        e.awaitLog name "its worker could not start: execve: "
      else
        pure false
    expectMeasured outlives told
        "the log of a session whose binary's file is gone says why it gave no worker"
  finally
    e.killAll #[name]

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

private def coreLimits (pid : UInt32) : IO (Option (String × String)) := do
  let key := "Max core file size"
  let some line :=
    (lines (← readText s!"/proc/{pid}/limits")).find? (·.startsWith key) | return none
  match ((line.drop key.length).toString.splitOn " ").filter (!·.isEmpty) with
  | soft :: hard :: _ =>
    return some (soft, hard)
  | _ =>
    return none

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

private def owedWhole : IO Unit := do
  let taken ←
    IO.Process.output
        { cmd := "/bin/sh",
          args := #["-c", "ulimit -c 0; exec \"$0\" --take-owed 1000000", (← IO.appPath).toString],
          env := #[("LEAN_STACK_SIZE_KB", "8192")] }
  expect (taken.exitCode == 0 && taken.stdout == "1000000\n")
      s!"what a client is owed is taken up whole, however much it is \
        ({taken.exitCode}, {taken.stdout.quote}, {taken.stderr.quote})"

def skipped : String :=
  (String.fromUTF8? (ByteArray.mk (Hold.gapLine.filter (0x20 ≤ ·)).toArray)).getD ""

private def stepsAlone (e : Env) : IO Unit := do
  let path := s!"{e.dir}/alone.sock"
  let listener ← unixListen path
  try
    setNonblock listener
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

private def waitingCommands (e : Env) : IO Unit := do
  let name := "waiting"
  try
    let (startRc, _, _) ← e.cli #["start", name, "/bin/cat"]
    let some holder ← e.holderPid name | throw (IO.userError s!"no holder of '{name}'")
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
    discard <| await s!"the holder of {name} to end" (hasEnded holder)
    let record ← endOf e name
    expect
        (!killSays.isEmpty && killWaited && killRc == some 0 &&
          record == some (.ended (.signaled 1)))
        s!"a kill that waits at a stopped worker hangs the program up once when that worker is \
          killed ({killRc}, {repr record}; {killSaid.quote})"
  finally
    e.killAll #[name]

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
      let ended ← await "the program to have ended" (hasEnded program.pid)
      let killed ← killWorker e holder
      let (code, said) ← wait.finish s!"the wait for {name} to end"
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

private def withinSave (e : Env) : IO Unit := do
  let name := "saving"
  let path := s!"{e.dir}/{name}.ckpt"
  let tmp := path ++ ".tmp"
  let saved (text : String) : IO Bool := do
    let .ok bytes ← (IO.FS.readBinFile path).toBaseIO | return false
    return (Linger.Session.Checkpoint.loadBytes bytes).any fun ck =>
        hasText (ByteArray.mk (Terminal.Render.screenText ck.vt).toArray) text
  try
    let (startRc, _, _) ← e.cli #["start", name, "/bin/cat"]
    let first ← await s!"the first checkpoint of {name}" (System.FilePath.pathExists path)
    let some holder ← e.holderPid name | throw (IO.userError s!"no holder of '{name}'")
    let made ← plantFifo tmp
    let (sendRc, _, _) ← e.cli #["send", name, "kept\n"]
    let shown ← e.awaitCapture name "kept"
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
        (startRc == 0 && first && made && sendRc == 0 && shown && !before &&
          killed == some worker &&
          after)
        s!"a worker killed within a save leaves the checkpoint before it, and the next one saves \
          the session at once ({waits}, {before}, {killed}, {after})"
  finally
    e.killAll #[name]

private def withinEnding (e : Env) : IO Unit := do
  let name := "ending"
  let tmp := s!"{e.dir}/{name}.end.tmp"
  let script := "read -r line; echo \"left-$((6 * 7))\"; exit 3"
  try
    let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", script]
    let some holder ← e.holderPid name | throw (IO.userError s!"no holder of '{name}'")
    let made ← plantFifo tmp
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

private structure Watch where
  path : String
  seen : IO.Ref (Nat × Nat)
  still : IO.Ref Nat

private def Watch.size (w : Watch) : IO Nat := do
  return ((← (System.FilePath.metadata w.path).toBaseIO).toOption.map (·.byteSize.toNat)).getD 0

private def Watch.begin (path : String) : IO Watch := do
  let w : Watch := { path, seen := ← IO.mkRef (0, 0), still := ← IO.mkRef 0 }
  w.seen.set (← w.size, ← monotonicMs)
  return w

private def Watch.look (w : Watch) : IO Unit := do
  let now ← monotonicMs
  let size ← w.size
  let (was, since) ← w.seen.get
  if size != was then
    w.seen.set (size, now)
  else
    w.still.modify (max · (now - since))

private def stalledOut (worker : Pin) (since : Nat) (look : IO Unit := pure ()) : IO (Bool × Nat) :=
  do
  let ended ←
    await s!"a holder to end its worker {worker.pid}, which gets nowhere" (ms :=
        Hold.stallMs + hangMs) do
        look
        return !(← worker.alive) || (← hasEnded worker.pid)
  return (ended, (← monotonicMs) - since)

private def another (name : String) (holder old : UInt32) (look : IO Unit := pure ()) : IO Bool :=
  await s!"{name} to have another worker" do
    look
    return (← workerNow holder).any (· != old)

private def pauseMs : Nat := 2 * Hold.heldMs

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
          unless ended do
            discard <| killWorker e served.holder.pid
          let next ← another name served.holder.pid worker.pid watch.look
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
          let told ← e.awaitLog name (Shell.Daemon.silentLine Hold.stallMs)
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

private inductive Comer where
  | attach
  | viewer
  | capture
  | wait
  | kill
  deriving BEq

private def Comer.slug : Comer → String
  | .attach => "attach"
  | .viewer => "viewer"
  | .capture => "capture"
  | .wait => "wait"
  | .kill => "kill"

private def Comer.words : Comer → String
  | .attach => "an attach"
  | .viewer => "a read-only attach"
  | .capture => "a capture"
  | .wait => "a wait"
  | .kill => "a kill"

private def Comer.args (who : Comer) (name : String) : Array String :=
  match who with
  | .attach => #["attach", name]
  | .viewer => #["attach", "--read-only", name]
  | .capture => #["capture", name]
  | .wait => #["wait", name]
  | .kill => #["kill", name]

private def Comer.asksMs : Comer → Nat
  | .attach => 0
  | _ => Session.process.knocks 0

private def answerMs : Nat := Hold.stallMs + Hold.stallMs / 2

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
          unless ended do
            discard <| killWorker e served.holder.pid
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
          let told ← e.awaitLog name (Shell.Daemon.silentLine Hold.stallMs)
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
      let silent ← e.awaitLog name (Shell.Daemon.silentLine Hold.stallMs)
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
    if let some daemon← pinned.get then
      discard <| daemon.signal sigkill
      daemon.close
    e.killAll #[name]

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

private def peakKb (pid : UInt32) : IO (Option Nat) := do
  let .ok status ← (IO.FS.readFile s!"/proc/{pid}/status").toBaseIO | return none
  return (procField status "VmHWM").bind fun kb => (kb.splitOn " ").head?.bind (·.toNat?)

private def floodBytes : Nat := 8 * Hold.lateAhead

private def floodKb : Nat := 6 * Hold.lateAhead / 1024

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
          let soon := (← floodMs.get).isSome
          unless ended do
            discard <| killWorker e served.holder.pid
          let told ← e.awaitLog name (Shell.Daemon.silentLine Hold.stallMs)
          let unstarted ←
            if unstartable then
              let said ← e.awaitLog name "its worker could not start: "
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

private def smallAnswerMs : Nat := 5000

private def floodedSmall (e : Env) : IO Unit :=
  inTime fun play tell => do
    let name := s!"flooded-small{play}"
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
        unless ended do
          discard <| killWorker e served.holder.pid
        IO.FS.removeFile go
        let told ← e.awaitLog name (Shell.Daemon.silentLine Hold.stallMs)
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
  IO.sleep 1200
  return 0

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
