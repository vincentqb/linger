module

public import Verify.Harness
import Linger.App.CoreCode.Cli
import Linger.App.CoreCode.Client
import Linger.Session.CoreCode.Hold
import Linger.Session.CoreCode.Process
import Linger.Session.CoreCode.Record
import Linger.Session.CoreCode.Wire
import Linger.Session.Suites.Crash
import Linger.Session.WorldCode.Client
import Linger.Session.WorldCode.Daemon.Hold

public section

namespace Linger.Session.Suites.Keyboard

open Verify.Harness
open Os.Shell

private structure Attached where
  client : Verify.Harness.Client
  shown : IO.Ref ByteArray
  over : IO.Ref Bool
  reader : Task (Except IO.Error Unit)

private def Attached.start (e : Env) (name : String) (options : Array String := #[]) :
    IO Attached := do
  let client ← e.spawn (#["attach"] ++ options ++ #[name])
  let shown ← IO.mkRef ByteArray.empty
  let over ← IO.mkRef false
  let follow : IO Unit := do
    while !(← over.get) do
      if (← poll #[client.fd] #[POLLIN] 50)[0]! != 0 then
        let some bytes ← read client.fd 65536 | return
        shown.modify (· ++ bytes)
  return { client, shown, over, reader := ← IO.asTask follow .dedicated }

private def Attached.says (a : Attached) (text : String) (past : Nat := 0) : IO Bool :=
  await s!"an attach to write {text.quote}" do
    let shown ← a.shown.get
    return hasText (shown.extract past shown.size) text

private def Attached.ends (a : Attached) (what : String) : IO (Int64 × ByteArray) := do
  let code ← a.client.awaitExit what
  a.over.set (code == -1)
  discard <| IO.wait a.reader
  return (code, ← a.shown.get)

private def Attached.bye (a : Attached) : IO Unit := do
  a.over.set true
  discard <| IO.wait a.reader
  a.client.bye (sendDetach := false)

private def typist (typed : String) (writer : String := "exec cat >") : Array String :=
  #["/bin/sh", "-c",
    s!"stty raw -echo; : > {shellQuote typed}; echo up; {writer} {shellQuote typed}"]

private def started (e : Env) (name : String) (words : Array String) : IO (Bool × Served) := do
  let (startRc, _, _) ← e.cli (#["start", name] ++ words)
  let up ← e.awaitCapture name "up"
  let some served ← e.served name | throw (IO.userError s!"no daemon answered for '{name}'")
  return (startRc == 0 && up, served)

private def whileStill {α : Type} (held : Pin) (action : IO α) : IO (α × Bool) := do
  try
    let before :=
      (← held.signal sigstop) && (← await s!"the process {held.pid} to stop" (stopped held.pid))
    let made ← action
    return (made, before && (← stopped held.pid))
  finally
    discard <| held.signal sigcont

private def reads (name typed text : String) : IO Bool :=
  await s!"the program of {name} to read {text.length} characters typed" do
    return (← readText typed).length ≥ text.length

private def answerOn (fd : UInt32) : IO (Option Nat) := do
  let said ← drainToEnd fd "a line to be answered and closed"
  return Session.talk.answered said

private def linesServed (e : Env) : IO Unit := do
  let name := "lines"
  let typed := s!"{e.dir}/{name}.typed"
  let fds ← IO.mkRef ([] : List UInt32)
  let line : IO UInt32 := do
    let fd ← e.line name
    fds.modify (fd :: ·)
    return fd
  let type (fd : UInt32) (text : String) : IO Unit := writeAll fd text.toUTF8
  try
    let (up, served) ← started e name (typist typed)
    served.close
    let first ← line
    type first "one "
    let one ← reads name typed "one "
    let mut held : List UInt32 := []
    for _ in [1:Shell.Daemon.linesCap] do
      let fd ← line
      type fd "."
      held := held ++ [fd]
    let full := "one ".pushn '.' held.length
    let all ← reads name typed full
    let more ← line
    type more "more"
    let some last := held.getLast? | throw (IO.userError "the holder keeps one line")
    let mut among := true
    for text in [full ++ "x", full ++ "xy"] do
      type last (text.drop (text.length - 1)).toString
      among := among && (← reads name typed text)
    let waits := (← readText typed) == full ++ "xy"
    fds.modify (·.erase first)
    close first
    let whole := full ++ "xymore"
    let came := (← reads name typed whole) && (← readText typed) == whole
    let (killRc, _, _) ← e.cli #["kill", name]
    let answers ← (held ++ [more]).mapM answerOn
    let gone ←
      await s!"the keyboard of {name} to go" do
          return !(← System.FilePath.pathExists s!"{e.dir}/{name}.keys")
    expect (up && one && all && among && waits && came)
        s!"what is typed on a line to a session's keyboard reaches its program, and one line more \
          than the {Shell.Daemon.linesCap} it keeps waits until one of them closes ({one}, {all}, \
          {among}, {waits}, {came})"
    expect
        (killRc == 0 && gone && answers == held.dropLast.map (fun _ => some 1) ++ [some 3, some 4])
        s!"as a session ends, each line hears how many bytes were typed on it, and the keyboard's \
          file goes ({answers.eraseDups}, gone {gone})"
  finally
    for fd in ← fds.get do
      close fd
    e.killAll #[name]

private def printable (size : Nat) : ByteArray :=
  ByteArray.mk ((Array.range size).map fun i => UInt8.ofNat (0x21 + i % 89))

private def sendBytes (e : Env) (name : String) (bytes : ByteArray) : IO Beside := do
  let (input, send) ← e.sending name
  discard <|
      IO.asTask
        (do
          input.write bytes
          input.flush)
        .dedicated
  return send

private def sentStill (e : Env) : IO Unit := do
  let name := "sent-still"
  let typed := s!"{e.dir}/{name}.typed"
  try
    let (up, served) ← started e name (typist typed)
    try
      let some worker := served.worker | throw (IO.userError s!"no worker of '{name}'")
      let ((text, input, came), still) ←
        whileStill worker do
            let text ← e.cliTimeout #["send", name, "text "]
            let input ←
              (← sendBytes e name "input".toUTF8).finish
                  s!"the send of standard input to {name} to end"
            return (text.map (·.1), input.1, ← reads name typed "text input")
      let got ← readText typed
      expect (up && still && text == some 0 && input == some 0 && came && got == "text input")
          s!"a send of a text and one of standard input are done while their session's worker is \
            stopped, and the program reads what they typed ({text}, {input}, {got.quote})"
    finally
      served.close
  finally
    e.killAll #[name]

private def sentHeld (e : Env) (full : Bool) : IO Unit := do
  let name := if full then "sent-queued" else "sent-held"
  let what :=
    if full then
      "a send waits for room in the queue of its session's keyboard, saying that it has no answer \
        yet, and is done once it has one"
    else
      "a send waits for its session's holder, saying that it asked, and is done once the program \
        was given its text, before what is typed after"
  if full && System.Platform.isOSX then
    expectMeasured false true what
    return
  let typed := s!"{e.dir}/{name}.typed"
  let fillers ← IO.mkRef ([] : List UInt32)
  let fill : IO Bool := do
    for _ in [0:1024] do
      match ← unixConnect s!"{e.dir}/{name}.keys" true with
      | .ok fd =>
        fillers.modify (fd :: ·)
      | .error why =>
        return why == .busy
    return false
  let empty : IO Unit := do
    for fd in ← fillers.modifyGet (·, []) do
      close fd
  try
    let (up, served) ← started e name (typist typed)
    try
      let ((send, waits), still) ←
        whileStill served.holder do
            let ready ←
              if full then
                fill
              else
                pure true
            let send ← e.beside #["send", name, "sent "]
            let says ← send.says (Linger.App.client.waitingSays name !full)
            return (send, ready && says && !(← send.ended))
      empty
      let (code, said) ← send.finish s!"the send to {name} to end"
      let line ← e.line name
      writeAll line "typed".toUTF8
      close line
      let read ← reads name typed "sent typed"
      let got ← readText typed
      expect (up && waits && still && code == some 0 && read && got == "sent typed")
          s!"{what} (waits {waits}, exit {code}, read {got.quote}: {said.quote})"
    finally
      empty
      served.close
  finally
    e.killAll #[name]

private def sentUnread (e : Env) : IO Unit := do
  let name := "sent-unread"
  let typed := s!"{e.dir}/{name}.typed"
  let go := s!"{e.dir}/{name}.go"
  let script := s!"stty raw -echo; echo up; {untilExists e.dir go}; exec cat > {shellQuote typed}"
  let less := Session.Hold.typeAhead / 4
  let bytes := printable (less + 2 * Session.Hold.typeAhead)
  try
    let (up, served) ← started e name #["/bin/sh", "-c", script]
    let holder := served.holder.pid
    served.close
    let kept ←
      (← sendBytes e name (bytes.extract 0 less)).finish s!"the send of what {name} keeps to end"
    let send ← sendBytes e name (bytes.extract less bytes.size)
    let says ← send.says (Linger.App.client.waitingSays name true)
    let killed ← Crash.killWorker e holder
    let waits := says && killed.isSome && !(← send.ended)
    IO.FS.writeFile go ""
    let (code, said) ← send.finish s!"the send of more than {name} keeps to end"
    let read ←
      await s!"the program of {name} to read all of it" do
          return (← (System.FilePath.metadata typed).toBaseIO).toOption.any
              (·.byteSize.toNat ≥ bytes.size)
    let got ← IO.FS.readBinFile typed
    expect (up && kept.1 == some 0)
        s!"a send of {less} bytes to a program that reads none of them is done at once \
          ({kept.1}: {kept.2.quote})"
    expect (waits && code == some 0 && read && got == bytes)
        s!"a send of {bytes.size - less} bytes to a program that reads none of them waits, saying \
          so, though the session's worker is killed, and is done once it reads, which gives it all \
          of them in order (waits {waits}, exit {code}: {said.quote}; read {got.size}, the same: \
          {got == bytes})"
  finally
    e.killAll #[name]

private def givenOf (name : String) (ended : Option UInt32 × String) : Option (Nat × Nat) :=
  match (((ended.2.splitOn " was given ").getLastD "").splitOn " ").filterMap String.toNat? with
  | [count, total] =>
    let (code, said) := sendAnswer name total (.typed count)
    if ended == (some code, said) then some (count, total) else none
  | _ => none

private def sentShort (e : Env) : IO Unit := do
  let short := "sent-short"
  let after := "sent-after"
  let typed := s!"{e.dir}/{short}.typed"
  let first := 1000
  let bytes := printable (2 * Session.Hold.typeAhead)
  try
    let (up, served) ←
      started e short
          #["/bin/sh", "-c", s!"stty raw -echo; echo up; head -c {first} > {shellQuote typed}"]
    served.close
    let ended ← (← sendBytes e short bytes).finish s!"the send to {short} to end"
    expect
        (up &&
          (givenOf short ended).any fun (count, total) =>
            first ≤ count && count < total && total ≤ bytes.size)
        s!"a send whose program ends before it was given all of it is not done, saying how much it \
          was given (exit {ended.1}: {ended.2.quote})"
    let (up, served) ← started e after #["/bin/sh", "-c", "echo up; exec sleep 600"]
    try
      let some worker := served.worker | throw (IO.userError s!"no worker of '{after}'")
      let some program ← e.program after | throw (IO.userError s!"no program of '{after}'")
      let line ← e.line after
      try
        let ((heard, sent), still) ←
          whileStill worker do
              discard <| program.signal sigkill
              let heard ← answerOn line
              return (heard, ← e.cliTimeout #["send", after, "late"])
        let sent := sent.map fun (code, _, err) => (code, err)
        expect (up && still && heard == some 0 && sent == some (sendAnswer after 4 (.typed 0)))
            s!"a send to a session whose program had ended finds no session, at once, while its \
              worker is stopped ({sent})"
      finally
        close line
        program.close
    finally
      served.close
  finally
    e.killAll #[short, after]

private def sentUntold (e : Env) : IO Unit := do
  let name := "sent-untold"
  let record := s!"{e.dir}/{name}.end"
  let keys := s!"{e.dir}/{name}.keys"
  let keyboard ← unixListen keys
  let waits := Linger.App.cli.render { text := Linger.App.client.waitingSays name true }
  let sent (left : Linger.Session.Record) (heard : Linger.App.Send.Heard) :
    IO (Bool × Option UInt32 × String) := do
    IO.FS.writeBinFile record (ByteArray.mk (Linger.Session.Record.encode left).toArray)
    let send ← e.beside #["send", name, "late"]
    discard <|
        await s!"the send to {name} to end, each of its lines closed" do
          repeat
            let some line ← Shell.Daemon.takeConn keyboard | break
            close line
          send.ended
    let (code, said) := sendAnswer name 4 heard
    let ended ← send.finish s!"the send to {name} to end"
    return ([said, waits ++ said].any fun said => ended == (some code, said), ended)
  try
    setNonblock keyboard
    let (gone, over) ← sent (.ended (.exited 0)) .gone
    let (cut, lost) ← sent (.running none) .cut
    expect (gone && cut)
        s!"a send whose line closes and says nothing finds no session once its session's record \
          says that it ended, and else cannot tell ({over}, {lost})"
  finally
    close keyboard
    for path in [record, keys] do
      discard <| (IO.FS.removeFile path).toBaseIO

private def Attached.isIn (a : Attached) (e : Env) (name mark : String) : IO Bool := do
  let counted ← e.awaitClients name 1
  a.client.type mark
  return counted && (← a.says mark)

private def typedAcross (e : Env) : IO Unit := do
  let name := "typist"
  let typed := s!"{e.dir}/{name}.typed"
  try
    let (up, served) ← started e name (typist typed "exec tee")
    let holder := served.holder.pid
    served.close
    let attach ← Attached.start e name
    try
      let attached ← e.awaitClients name 1
      let mut text := ""
      let mut reached := true
      let mut inside := true
      for k in [1:4] do
        inside := inside && (← attach.isIn e name s!"[{k}]")
        text := text ++ s!"[{k}]"
        let some worker ← e.daemon name | throw (IO.userError s!"no worker of '{name}'")
        try
          let block := String.join ((List.range 1000).map fun i => s!"{k}.{i} ")
          text := text ++ block
          let want := text
          let (came, still) ←
            whileStill worker do
                return (← attach.client.paste block s!"the attach to take block {k}") &&
                    (← reads name typed want)
          reached := reached && came && still
        finally
          worker.close
        reached := reached && (← Crash.killWorker e holder).isSome
        attach.client.type s!"<{k}>"
        text := text ++ s!"<{k}>"
      let mut killed := 0
      for k in [1:9] do
        inside := inside && (← attach.isIn e name s!"|{k}|")
        text := text ++ s!"|{k}|"
        attach.client.type s!"({k})"
        text := text ++ s!"({k})"
        if (← Crash.killWorker e holder).isSome then
          killed := killed + 1
      let read ← reads name typed text
      attach.client.type "\r\n<last>"
      text := text ++ "\r\n<last>"
      let shows ← attach.says "<last>"
      let back ← e.awaitClients name 1
      attach.client.detach
      let (code, shown) ← attach.ends s!"the attach of {name} to exit"
      let got ← readText typed
      expect (up && attached && inside && reached && killed == 8 && read && got == text)
          s!"what is typed at an attach reaches the program in order and once, while its session's \
            worker is stopped and as one after another is killed (typed {text.length}, read \
            {got.length}, the same: {got == text}; while stopped {reached}, {killed} killed, each \
            once the attach was in: {inside})"
      expect (shows && back && code == 0 && hasText shown s!"detached from '{name}'")
          s!"an attach stays through the ends of its session's workers, showing what the program \
            writes after, until its person detaches (shows {shows}, exit {code})"
    finally
      attach.bye
  finally
    e.killAll #[name]

private def interrupted (e : Env) : IO Unit := do
  let name := "interrupted"
  let ints := s!"{e.dir}/{name}.ints"
  let script := s!"trap 'echo int >> {shellQuote ints}' INT; echo up; while :; do sleep 0.05; done"
  try
    let (up, served) ← started e name #["/bin/sh", "-c", script]
    try
      let some worker := served.worker | throw (IO.userError s!"no worker of '{name}'")
      let attach ← Attached.start e name
      try
        let attached ← e.awaitClients name 1
        let (heard, still) ←
          whileStill worker do
              attach.client.type "\x03"
              await s!"the program of {name} to be interrupted" (return !(← readText ints).isEmpty)
        attach.client.detach
        let (code, _) ← attach.ends s!"the attach of {name} to exit"
        expect (up && attached && heard && still && code == 0)
            s!"Ctrl-C typed at an attach interrupts the program while the session's worker is \
              stopped (heard {heard}, still stopped {still}, exit {code})"
      finally
        attach.bye
    finally
      served.close
  finally
    e.killAll #[name]

private def attachedStill (e : Env) (name : String) (words : Array String) (keys back what : String)
    (heard : IO Bool) (leaves : Bool) : IO Unit := do
  try
    let (up, served) ← started e name words
    try
      let some worker := served.worker | throw (IO.userError s!"no worker of '{name}'")
      let held :=
        (← worker.signal sigstop) && (← await s!"the worker of {name} to stop" (stopped worker.pid))
      let attach ← Attached.start e name
      try
        let waits ← attach.says (Linger.App.client.waitingSays name false)
        attach.client.type keys
        let came ← heard
        let shows ←
          if leaves then
            pure true
          else
            pure ((← stopped worker.pid) && (← worker.signal sigcont) && (← attach.says back))
        attach.client.detach
        let (code, shown) ← attach.ends s!"the attach of {name} to exit"
        let still ← stopped worker.pid
        let then' :=
          if leaves then "leaves while it still is" else "shows the session once it goes on"
        expect
            (up && held && waits && came && shows && code == 0 && still == leaves &&
              hasText shown s!"detached from '{name}'")
            s!"{what} at an attach that begins while the session's worker is stopped, which tells \
              that it waits and {then'} (told {waits}, heard {came}, shown {shows}, exit {code})"
      finally
        attach.bye
        discard <| worker.signal sigcont
    finally
      served.close
  finally
    e.killAll #[name]

private def typedFirst (e : Env) : IO Unit := do
  let name := "typed-first"
  let typed := s!"{e.dir}/{name}.typed"
  attachedStill e name (typist typed) "early" "" "the program reads what is typed"
      (reads name typed "early") true

private def interruptedFirst (e : Env) : IO Unit := do
  let name := "interrupted-first"
  let ints := s!"{e.dir}/{name}.ints"
  let script :=
    s!"trap 'echo int >> {shellQuote ints}; echo caught' INT; echo up; \
      while :; do sleep 0.05; done"
  attachedStill e name #["/bin/sh", "-c", script] "\x03" "caught" "Ctrl-C interrupts the program"
      (await s!"the program of {name} to be interrupted" (return !(← readText ints).isEmpty)) false

private def reopened (e : Env) : IO Unit := do
  let name := "reopened"
  let file (what : String) := s!"{e.dir}/{name}.{what}"
  let script :=
    s!"echo up; exec < /dev/null > /dev/null 2>&1; : > {shellQuote (file "shut")}\n" ++
      s!"{untilExists e.dir (file "go")}\n" ++
      "exec < /dev/tty > /dev/tty 2>&1; echo back; read early; read late\n" ++
      s!"echo \"$early $late\" > {shellQuote (file "typed")}\n" ++
      s!"yes | head -c 1000000; : > {shellQuote (file "done")}; exec sleep 1000"
  try
    let (up, served) ← started e name #["/bin/sh", "-c", script]
    served.close
    let shut ← awaitPath (file "shut")
    let (earlyRc, _, _) ← e.cli #["send", name, "early\r"]
    IO.FS.writeFile (file "go") ""
    let back ← e.awaitCapture name "back"
    let (lateRc, _, _) ← e.cli #["send", name, "late\r"]
    let ran ← awaitPath (file "done")
    let got ← readText (file "typed")
    expect (up && shut && earlyRc == 0 && back && lateRc == 0 && ran && got == "early late\n")
        s!"a program that closed its terminal and opened it again is heard, reads what was typed \
          meanwhile and what is typed then, and runs on (heard {back}, read {got.quote}, ran {ran})"
  finally
    e.killAll #[name]

private def leavesWhole (e : Env) : IO Unit := do
  let name := "leaver"
  let typed := s!"{e.dir}/{name}.typed"
  try
    let (up, served) ← started e name (typist typed)
    try
      let some worker := served.worker | throw (IO.userError s!"no worker of '{name}'")
      let attach ← Attached.start e name
      try
        let attached ← e.awaitClients name 1
        let ((code, shown, came), still) ←
          whileStill worker do
              attach.client.type "last\x1c"
              let (code, shown) ← attach.ends s!"the attach of {name} to exit"
              return (code, shown, ← reads name typed "last")
        let got ← readText typed
        expect
            (up && attached && still && code == 0 && came && got == "last" &&
              hasText shown s!"detached from '{name}'")
            s!"an attach detached right after a key leaves, and the program reads the key, though \
              the session's worker is stopped ({got.quote}, still stopped {still}, exit {code})"
      finally
        attach.bye
    finally
      served.close
  finally
    e.killAll #[name]

private def heldBack (e : Env) : IO Unit := do
  let name := "held-back"
  let typed := s!"{e.dir}/{name}.typed"
  let go := s!"{e.dir}/{name}.go"
  let script :=
    s!"stty raw -echo; echo up; while [ ! -e {shellQuote go} ]; do sleep 0.05; done; \
      exec cat > {shellQuote typed}"
  let pasted := printable (Session.Hold.typeAhead + 3 * Linger.Session.Attach.holdCap)
  try
    let (up, served) ← started e name #["/bin/sh", "-c", script]
    let holder := served.holder.pid
    served.close
    let attach ← Attached.start e name
    try
      let attached ← e.awaitClients name 1
      let took ← IO.mkRef 0
      let kept ←
        await s!"the attach of {name} to take what its session keeps" do
            let before ← took.get
            let more ← attach.client.fill (pasted.extract before pasted.size) 1000
            took.set (before + more)
            return Session.Hold.typeAhead ≤ before + more
      let held ← took.get
      let killed ← Crash.killWorker e holder
      IO.FS.writeFile go ""
      let rest ←
        attach.client.put (pasted.extract held pasted.size)
            s!"the attach of {name} to take the rest"
      let read ←
        await s!"the program of {name} to read all of it" do
            return (← (System.FilePath.metadata typed).toBaseIO).toOption.any
                (·.byteSize.toNat ≥ pasted.size)
      attach.client.detach
      let (code, _) ← attach.ends s!"the attach of {name} to exit"
      let got ← IO.FS.readBinFile typed
      expect
          (up && attached && kept && held < pasted.size && killed.isSome && rest && read &&
            code == 0 &&
            got == pasted)
          s!"a program that reads nothing holds its typist back once it has {held} of {pasted.size} \
            bytes to read, and reads all of them once it reads, in order (read {got.size}, the \
            same: {got == pasted}; exit {code})"
    finally
      attach.bye
  finally
    e.killAll #[name]

private def runsOn (e : Env) (ends : Bool) : IO Unit := do
  let name := if ends then "ends-unheard" else "runs-on"
  let wrote := s!"{e.dir}/{name}.wrote"
  let typed := s!"{e.dir}/{name}.typed"
  let row := "a row of its output"
  let quiet := String.join (List.replicate 410 "\\033[m")
  let script :=
    s!"stty -echo; : > {shellQuote typed}; echo up; read -r line\n" ++
      s!"yes \"$(printf '{row}{quiet}')\" | head -c 10000000; : > {shellQuote wrote}\n" ++
      s!"while read -r line; do echo \"$line\" >> {shellQuote typed}\n" ++
      "[ \"$line\" = after ] && echo \"read $line\"; done; exit 7"
  try
    let (up, served) ← started e name #["/bin/sh", "-c", script]
    try
      let some worker := served.worker | throw (IO.userError s!"no worker of '{name}'")
      let some program ← e.program name | throw (IO.userError s!"no program of '{name}'")
      let attach ← Attached.start e name
      try
        let attached ← e.awaitClients name 1
        let held :=
          (← worker.signal sigstop) &&
            (← await s!"the worker of {name} to stop" (stopped worker.pid))
        attach.client.type "go\r"
        let ran ← awaitPath wrote
        attach.client.type "meanwhile\r"
        let one ← reads name typed "meanwhile\n"
        attach.client.type "again\r"
        let heard := one && (← reads name typed "meanwhile\nagain\n")
        if ends then
          attach.client.type "\x04"
          discard <| await s!"the program of {name} to end" (hasEnded program.pid)
        let still ← stopped worker.pid
        expect (up && attached && held && ran && heard && still)
            s!"a program that writes ten megabytes while its session's worker is stopped writes \
              them all, and reads what is typed at an attach (wrote {ran}, read {heard}, still \
              stopped {still})"
        discard <| worker.signal (if ends then sigkill else sigcont)
        unless ends do
          discard <| attach.says Crash.skipped
          attach.client.type "after\r"
          discard <| attach.says "read after"
          attach.client.type "\x04"
        let (code, shown) ← attach.ends s!"the attach of {name} to exit"
        let told := hasText shown s!"session '{name}' ended (status 7)"
        let (kept, rest) :=
          ((lines (← e.out #["capture", "--history", name])).filter (· != "")).span
            (· != Crash.skipped)
        let last := (rest.drop 2).takeWhile (· == row)
        let next := rest.drop (2 + last.length)
        let whole := kept.length > 10 && (kept.drop 1).dropLast.all (· == row) && last.length > 1000
        expect (whole && next == (if ends then [] else ["read after"]) && code == 7 && told)
            s!"{if ends then "the next worker" else "that worker, once it goes on,"} shows one \
              line in place of the output that the session lost, before what the program wrote \
              last, and tells how the program ended ({kept.length} rows before it and \
              {last.length} after, whole {whole}, then {next.take 5}; exit {code})"
      finally
        attach.bye
        program.close
    finally
      served.close
  finally
    e.killAll #[name]

private def watchedAcross (e : Env) : IO Unit := do
  let name := "watched"
  let typed := s!"{e.dir}/{name}.typed"
  try
    let (up, served) ← started e name (typist typed)
    let holder := served.holder.pid
    served.close
    let attach ← Attached.start e name #["--read-only"]
    try
      let attached := (← e.awaitClients name 1) && (← attach.says "up")
      attach.client.type "unheard"
      let past := (← attach.shown.get).size
      let killed ← Crash.killWorker e holder
      let again ← attach.says "up" past
      let (sendRc, _, _) ← e.cli #["send", name, "sent"]
      let read ← reads name typed "sent"
      attach.client.detach
      let (code, _) ← attach.ends s!"the attach of {name} to exit"
      let got ← readText typed
      expect
          (up && attached && killed.isSome && again && sendRc == 0 && read && got == "sent" &&
            code == 0)
          s!"a read-only attach shows its session again once its worker was killed, and types \
            nothing (shows {again}, read {got.quote}, exit {code})"
    finally
      attach.bye
  finally
    e.killAll #[name]

private def whileTaken {α : Type} (e : Env) (name : String) (goesOn : IO Bool) (act : IO α) :
    IO (Hold α) := do
  let record := s!"{e.dir}/{name}.end"
  let gate := s!"{record}.gate"
  let (attempt, release) ← nameTry e.dir name
  let free ←
    await s!"the session {name} to let its name go" do
        let taken ← attempt
        discard release
        return taken
  let bytes ← IO.FS.readBinFile record
  let plant : IO Bool := do
    try
      let made ← IO.Process.output { cmd := "mkfifo", args := #[gate] }
      if made.exitCode != 0 then
        return false
      IO.FS.hardLink gate s!"{gate}.link"
      IO.FS.rename s!"{gate}.link" record
      return true
    catch _ =>
      return false
  let over ← IO.mkRef false
  let made ← plant
  let taking ←
    IO.asTask (prio := .dedicated) do
        let mut planted := made
        while planted do
          let (taken, again) ←
            IO.FS.withFile gate .write fun writer => do
                IO.FS.removeFile gate
                try
                  let took ←
                    if ← over.get then
                      pure false
                    else
                      attempt
                  let taken := took && !(← over.get)
                  let again ←
                    if taken || (← over.get) then
                      pure false
                    else
                      plant
                  unless again do
                    placeFile 0o600 record bytes
                  return (taken, again)
                finally
                  writer.write bytes
                  writer.flush
          if taken then
            return true
          discard release
          planted := again
        return false
  whileHeld
      (do
        let (holds, lets) ← nameTry e.dir name
        let held ← holds
        let reading ← IO.asTask (prio := .dedicated) (IO.FS.readBinFile record)
        let read ←
          await s!"a reader that holds the name {name} to have its end record"
              (IO.hasFinished reading)
        discard lets
        let whole := if read then reading.get.toOption == some bytes else false
        let served := held && whole && !(← IO.hasFinished taking)
        let went ← goesOn
        let looked ← await s!"the attach of {name} to read its end record" (IO.hasFinished taking)
        if free && made && served && went && looked then
          IO.ofExcept (← IO.wait taking)
        else
          return false)
      (do
        over.set true
        release)
      stopMs act

private def endedAway (e : Env) (gone : Bool) (taken : Bool := false) : IO Unit := do
  let name := if taken then "ended-taken" else if gone then "ended-gone" else "ended-away"
  let go := s!"{e.dir}/{name}.go"
  let script :=
    s!"echo up; while [ ! -e {go} ]; do sleep 0.05; done; echo \"left-$((6 * 7))\"; exit 3"
  try
    let (up, served) ← started e name #["/bin/sh", "-c", script]
    try
      let some worker := served.worker | throw (IO.userError s!"no worker of '{name}'")
      let some program ← e.program name | throw (IO.userError s!"no program of '{name}'")
      let attach ← Attached.start e name
      try
        let attached ← e.awaitClients name 1
        let held :=
          (← worker.signal sigstop) &&
            (← await s!"the worker of {name} to stop" (stopped worker.pid))
        let away ←
          if gone then
            pure
                ((← signalChild attach.client.pid sigstop) &&
                  (← await s!"the attach of {name} to stop" (stopped attach.client.pid)))
          else
            pure true
        IO.FS.writeFile go ""
        let ended ← await s!"the program of {name} to end" (hasEnded program.pid)
        let killed ← signalEnds worker sigkill s!"the worker of {name}, killed, to be gone"
        let left ←
          if gone then
            await s!"the session {name} to stop listening" do
                return !(← System.FilePath.pathExists s!"{e.dir}/{name}.sock")
          else
            pure true
        let goesOn := if gone then signalChild attach.client.pid sigcont else pure true
        let looks := attach.says "left-42"
        let (left, shows) ←
          if taken then
            let looked ← whileTaken e name goesOn looks
            pure (left && looked.taken && looked.released, looked.result)
          else
            pure (left && (← goesOn), ← looks)
        attach.client.detach
        let (code, shown) ← attach.ends s!"the attach of {name} to exit"
        expect
            (up && attached && held && away && ended && killed && left && shows && code == 3 &&
              hasText shown s!"session '{name}' ended (status 3)" &&
              !hasText shown "connection lost")
            s!"an attach whose program exits while no worker serves it shows the screen it left \
              and tells how it ended{if gone then ", its session gone by then" else ""}\
              {if taken then " and its name taken for a while" else ""} (shows {shows}, \
              exit {code})"
      finally
        attach.bye
        program.close
    finally
      served.close
  finally
    e.killAll #[name]

private def detachedElsewhere (e : Env) : IO Unit := do
  let name := "detached"
  try
    let (startRc, _, _) ← e.cli #["start", name, "/bin/cat"]
    let attach ← Attached.start e name
    try
      let attached ← e.awaitClients name 1
      let (detachRc, _, _) ← e.cli #["detach", name]
      let (code, shown) ← attach.ends s!"the attach of {name} to exit"
      let left ← e.awaitClients name 0
      expect
          (startRc == 0 && attached && detachRc == 0 && code == 0 && left &&
            hasText shown s!"detached from '{name}'" &&
            !hasText shown "connection lost")
          s!"an attach another command detaches leaves as one its person detaches (exit {code})"
    finally
      attach.bye
  finally
    e.killAll #[name]

private def turnSays (turn : String) (nth : Nat) : List Linger.Session.Wire.Msg × Bool :=
  let screen := s!"turn {nth}\r\n"
  match turn with
  | "cut" => ([.output (screen ++ "\x1b[3").toUTF8.toList], true)
  | "whole" => ([.output screen.toUTF8.toList, .saving false], true)
  | "stays" => ([.output screen.toUTF8.toList, .saving false], false)
  | _ => ([], false)

def losingSession (base : String) (turns : List String) : IO UInt32 := do
  let listener ← unixListen s!"{base}.sock"
  let keyboard ← unixListen s!"{base}.keys"
  setNonblock listener
  setNonblock keyboard
  let fresh : Linger.Session.Wire.Decoder := {}
  let mut attaches := 0
  let mut sizes := 0
  let mut views : List (UInt32 × Linger.Session.Wire.Decoder) := []
  let mut lines : List UInt32 := []
  let mut typed := ByteArray.empty
  IO.FS.writeFile s!"{base}.attaches" "0"
  IO.FS.writeFile s!"{base}.sizes" "0"
  IO.FS.writeFile s!"{base}.typed" ""
  IO.FS.writeFile s!"{base}.ready" ""
  let deadline := (← monotonicMs) + outlastMs
  while (← monotonicMs) < deadline do
    let fds := #[listener, keyboard] ++ (views.map (·.1)).toArray ++ lines.toArray
    let revs ← poll fds (fds.map fun _ => POLLIN) 100
    let ready (fd : UInt32) : Bool := (fds.zip revs).any fun (polled, r) => polled == fd && r != 0
    let mut kept : List (UInt32 × Linger.Session.Wire.Decoder) := []
    for (fd, dec) in views do
      unless ready fd do
        kept := kept ++ [(fd, dec)]
        continue
      let some bytes := (← (read fd 65536).toBaseIO).toOption.join |
        close fd
        continue
      let (dec, msgs) := dec.feed bytes.toList
      let mut closes := false
      for m in msgs do
        let says ←
          match m with
          | .info =>
            let fields := s!"pid\t1\ncmd\tfixture\nwire\t{Linger.Session.Wire.protocol}\n"
            pure [.infoReply fields.toUTF8.toList, .done]
          | .attach .. =>
            let turn := (turns[attaches]? <|> turns.getLast?).getD "mute"
            attaches := attaches + 1
            IO.FS.writeFile s!"{base}.attaches" (toString attaches)
            let (says, last) := turnSays turn attaches
            closes := last
            pure says
          | .resize .. =>
            sizes := sizes + 1
            IO.FS.writeFile s!"{base}.sizes" (toString sizes)
            pure []
          | _ =>
            pure []
        discard <|
            (writeAll fd (ByteArray.mk (says.flatMap Linger.Session.wire.encode).toArray)).toBaseIO
      if closes then
        close fd
      else
        kept := kept ++ [(fd, dec)]
    let mut open' := []
    for fd in lines do
      if ready fd then
        match (← (read fd 65536).toBaseIO).toOption.join with
        | some bytes =>
          typed := typed ++ bytes
          IO.FS.writeBinFile s!"{base}.typed" typed
          open' := open' ++ [fd]
        | none =>
          close fd
      else
        open' := open' ++ [fd]
    if let some fd← Shell.Daemon.takeConn listener then
      kept := kept ++ [(fd, fresh)]
    if let some fd← Shell.Daemon.takeConn keyboard then
      open' := open' ++ [fd]
    views := kept
    lines := open'
  return 1

private def typedAt (base : String) : IO String := do
  let mark := "\x00"
  let marks (text : String) : Nat := (text.splitOn mark).length
  let text ← IO.mkRef (← readText s!"{base}.typed")
  let before := marks (← text.get)
  let .ok fd ← unixConnect s!"{base}.keys" | throw (IO.userError s!"{base} has no keyboard")
  try
    writeAll fd mark.toUTF8
    discard <|
        await s!"the fixture session at {base} to read a mark" do
          text.set (← readText s!"{base}.typed")
          return before < marks (← text.get)
  finally
    close fd
  return (← text.get).replace mark ""

private def passedOn (attach : Attached) (base : String) : IO Bool := do
  let mut heard := true
  for k in [1:4] do
    attach.client.resize (UInt32.ofNat (100 + k)) 30
    let next ←
      await s!"the fixture session at {base} to hear of size {k}" do
          return (← readText s!"{base}.sizes") == toString k
    heard := heard && next
  return heard

private def besideLosing {α : Type} (e : Env) (name : String) (turns : List String)
    (f : Attached → IO α) : IO (α × Int64 × ByteArray × String × String) := do
  let base := s!"{e.dir}/{name}"
  let session ←
    launch
        (IO.Process.spawn
          { cmd := (← IO.appPath).toString, args := #["--losing-session", base] ++ turns.toArray,
            stdout := .null, stderr := .null })
  try
    unless ← awaitPath s!"{base}.ready" do
      throw (IO.userError s!"the fixture session {name} did not become ready")
    let attach ← Attached.start e name
    try
      let made ← f attach
      let (code, shown) ← attach.ends s!"the attach of {name} to exit"
      return (made, code, shown, ← readText s!"{base}.attaches", ← typedAt base)
    finally
      attach.bye
  finally
    reapOrKill session 0
    for suffix in ["sock", "keys"] do
      discard <| (IO.FS.removeFile s!"{base}.{suffix}").toBaseIO

private def lostConnections (e : Env) : IO Unit := do
  let cap := Linger.Session.Attach.futileCap
  let whole := cap + 2
  let ((), code, shown, attaches, _) ← besideLosing e "futile" ["cut"] fun _ => pure ()
  expect (code == 1 && attaches == toString cap && hasText shown "connection lost for 'futile'")
      s!"an attach gives up once {cap} connections in a row ended before the session's repaint was \
        whole ({attaches} attaches, exit {code})"
  let (shows, code, shown, attaches, _) ←
    besideLosing e "whole" (List.replicate whole "whole" ++ ["stays"]) fun attach => do
        let shows ← attach.says s!"turn {whole + 1}"
        attach.client.detach
        return shows
  expect
      (shows && code == 0 && attaches == toString (whole + 1) &&
        hasText shown "detached from 'whole'")
      s!"an attach attaches again however many connections end once the session's repaint was whole \
        ({attaches} attaches, exit {code})"
  let (shows, code, shown, _, _) ←
    besideLosing e "cut" ["cut", "stays"] fun attach => do
        let shows ← attach.says "turn 2"
        attach.client.detach
        return shows
  let ended := hasText shown "turn 1\r\n\x1b[3\x18"
  expect (shows && ended && code == 0)
      s!"an attach ends the control sequence its connection ended inside, before the next one's \
        repaint (shows {shows}, ended {ended}, exit {code})"
  let ((passed, early), code, _, _, typed) ←
    besideLosing e "mute" ["mute"] fun attach => do
        discard <|
            await "the fixture session to take the attach" do
              return (← readText s!"{e.dir}/mute.attaches") == "1"
        attach.client.type "early"
        let passed ← passedOn attach s!"{e.dir}/mute"
        let early ← typedAt s!"{e.dir}/mute"
        attach.client.detach
        return (passed, early)
  expect (passed && early == "early" && code == 0 && typed == "early")
      s!"what is typed before the session lets the attach in goes to the keyboard at once, and \
        once (before its person leaves {early.quote}, after {typed.quote}, exit {code})"

def run : IO UInt32 :=
  Env.suite "keyboard" fun e => do
    together
        [linesServed e, sentStill e, sentHeld e false, sentHeld e true, sentUnread e, sentShort e,
          sentUntold e, typedAcross e, interrupted e, typedFirst e, interruptedFirst e, reopened e,
          leavesWhole e, heldBack e, runsOn e false, runsOn e true, watchedAcross e,
          endedAway e false, endedAway e true, endedAway (← e.apart "taken") true true,
          detachedElsewhere e, lostConnections (← e.apart "lost")]

end Linger.Session.Suites.Keyboard
