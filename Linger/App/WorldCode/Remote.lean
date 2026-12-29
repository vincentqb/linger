module

public import Linger.App.CoreSpec
public import Linger.Target.CoreSpec
import Linger.App.CoreCode.Serve
import Linger.Target.CoreCode.Remote
public import Linger.Session.CoreCode.Wire -- shake: keep
public import Os.WorldCode.Command
import Linger.App.CoreCode.RemoteClient
import Linger.App.CoreCode.Relay
import ExactJSON.Solution.Read

public section

namespace Linger.App.Remote

open Os.Shell
open Linger.App.Serve

structure Asked where
  heard : Serve.Remote.Heard
  errors : List String
  overdue : Option (String × Bool) := none
  dead : Bool := false

def Asked.gaveUp (asked : Asked) (host : String) : Option (Api.Found × List String) :=
  asked.overdue.map fun (method, written) =>
    let found := Linger.App.Serve.remote.overdue method written
    (found,
      if asked.dead then Linger.App.Serve.remote.deadSays host (found == .untold) asked.errors
      else Linger.App.Serve.remote.overdueSays host (found == .untold) asked.errors)

def errorLines (text : String) : List String :=
  ((text.splitOn "\n").map Linger.Target.Remote.scrub).filter fun line => !line.trimAscii.isEmpty

private structure Talk where
  command : Command.Talk
  lines : IO.Ref (Linger.App.Serve.remote.H × List HostLine)

private def unstarted (cmd : String) (failure : SpawnFailure) : List String :=
  errorLines s!"could not execute '{cmd}': {failure.why}"

private def start (transport : Linger.Target.Remote.Transport) (terminal : Bool) :
    IO (Except (List String) Talk) := do
  match Linger.Target.Remote.argv transport with
  | cmd :: args =>
    match ← Command.talk cmd args.toArray (isolated := !terminal) with
    | .ok command =>
      return .ok { command, lines := ← IO.mkRef (Linger.App.Serve.remote.hostStart, []) }
    | .error failure =>
      return .error (unstarted cmd failure)
  | [] =>
    return .error []

def endMs : Nat := Os.hangMs

def endGraceMs : Nat := 1000

private def Talk.say (t : Talk) (text : String) : IO Bool := do
  return (← t.command.writeBy text.toUTF8 none) matches .whole

private def Talk.hangUp (t : Talk) : IO Unit := t.command.hangUp

private def Talk.finish (t : Talk) : IO UInt32 := do
  t.command.finishBy ((← monotonicMs) + endMs)

private def Talk.stop (t : Talk) : IO Unit := t.command.stop

private def Talk.errors (t : Talk) : IO String := do
  t.command.errorsBy ((← monotonicMs) + endMs)

private inductive Came where
  | line (line : HostLine)
  | ended
  | late

private def Talk.lineWith (t : Talk) (read : IO Command.Got) : IO Came := do
  repeat
    let (reader, ready) ←
      t.lines.modifyGet fun held => (held, (Linger.App.Serve.remote.hostStart, []))
    match ready with
    | line :: rest =>
      t.lines.set (reader, rest)
      return .line line
    | [] =>
      match ← read with
      | .bytes chunk =>
        let (reader, ended) := Linger.App.Serve.remote.hostFeed reader chunk
        t.lines.set (reader, ended.toList)
      | .ended =>
        return .ended
      | .late =>
        t.lines.set (reader, [])
        return .late
  return .ended

private def Talk.lineBy (t : Talk) (deadline : Option Nat) : IO Came :=
  t.lineWith (t.command.readBy deadline)

private def Talk.written (t : Talk) : IO Bool := do
  let ready ←
    try
      t.command.output.use fun fd => do
          let revents ← poll #[fd] #[POLLIN] 0
          return (revents[0]?.getD 0) != 0
    catch _ =>
      pure (some true)
  return ready != some false

private def Talk.readHeard (t : Talk) (heard : IO.Ref Nat) (quiet due : Option Nat) :
    IO Command.Got := do
  let silent := quiet.map ((← heard.get) + ·)
  let got ←
    match ← t.command.readBy (silent.toList ++ due.toList).min? with
    | .late =>
      let now ← monotonicMs
      if due.any (· ≤ now) then
        pure .late
      else if ← t.written then
        t.command.readBy none
      else
        pure .late
    | got =>
      pure got
  if got matches .bytes _ then
    heard.set (← monotonicMs)
  return got

private def Talk.line (t : Talk) : IO (Option HostLine) := do
  match ← t.lineBy none with
  | .line line =>
    return some line
  | _ =>
    return none

private def readLine (line : HostLine) : Option ExactJSON.Value :=
  (HostLine.read (ExactJSON.Value.reader Linger.Display.Listing.depth).run line).toOption

private def readAll (talk : Talk) (kept : List ExactJSON.Value) (deadline : Option Nat := none) :
    IO (List ExactJSON.Value × Bool) := do
  let mut kept := kept
  repeat
    match ← talk.lineBy deadline with
    | .ended =>
      break
    | .late =>
      return (kept, false)
    | .line line =>
      if let some message := readLine line then
        kept := Serve.Remote.keep kept message
  return (kept, true)

def kept (command : Command.Talk) : IO (List ExactJSON.Value) := do
  return (← readAll { command, lines := ← IO.mkRef (Linger.App.Serve.remote.hostStart, []) } []).1

private def answerTo (talk : Talk) (n : Int) (deadline : Option Nat) :
    IO (Except Unit (Option ExactJSON.Value)) := do
  repeat
    match ← talk.lineBy deadline with
    | .ended =>
      return .ok none
    | .late =>
      return .error ()
    | .line line =>
      if let some message := readLine line then
        if Serve.Remote.answers n message then
          return .ok (some message)
  return .ok none

private def finish (talk : Talk) (before : List ExactJSON.Value) : IO Asked := do
  talk.hangUp
  let (kept, ended) ← readAll talk (Serve.Remote.firsts before) (some ((← monotonicMs) + endMs))
  unless ended do
    talk.stop
  let status ← talk.finish
  return { heard := Linger.App.Serve.remote.heard kept status,
           errors := errorLines (← talk.errors) }

private def overdue (talk : Talk) (method : String) (written : Bool) : IO Asked := do
  talk.command.endBy endGraceMs
  return { heard := .silent, errors := errorLines (← talk.errors),
           overdue := some (method, written) }

private inductive Awaited where
  | answered (kept : List ExactJSON.Value)
  | overdue
  | silent

private def awaitAnswer (talk : Talk) (kept : List ExactJSON.Value) (due silence : Option Nat)
    (pending : IO Unit) : IO Awaited := do
  let mut kept := kept
  let heard ← IO.mkRef (← monotonicMs)
  while !kept.any (Serve.Remote.answers 2) do
    match ← talk.lineWith (talk.readHeard heard silence due) with
    | .ended =>
      return .answered kept
    | .late =>
      let now ← monotonicMs
      return if due.any (· ≤ now) then .overdue else .silent
    | .line line =>
      if let some message := readLine line then
        if Serve.Remote.pends message then
          pending
        kept := Serve.Remote.keep kept message
  return .answered kept

private def greet (talk : Talk) (client method : String) (answerMs : String → Option Nat) :
    IO (Except Asked ExactJSON.Value) := do
  let welcomed := (answerMs "initialize").map ((← monotonicMs) + ·)
  if
      (← talk.command.writeBy (Linger.App.Serve.remote.handshake client).toUTF8 welcomed) matches
        .late _ then
    return .error (← overdue talk method false)
  match ← answerTo talk 1 welcomed with
  | .ok (some hello) =>
    if Serve.Remote.shook [hello] then
      return .ok hello
    return .error (← finish talk [hello])
  | .ok none =>
    return .error (← finish talk [])
  | .error () =>
    return .error (← overdue talk method false)

def ask (transport : Linger.Target.Remote.Transport) (terminal : Bool) (client method : String)
    (params : ExactJSON.Value) (answerMs deadMs : String → Option Nat)
    (pending : IO Unit := pure ()) : IO Asked := do
  let talk ←
    match ← start transport terminal with
    | .ok talk =>
      pure talk
    | .error errors =>
      return { heard := .silent, errors }
  try
    let hello ←
      match ← greet talk client method answerMs with
      | .ok hello =>
        pure hello
      | .error asked =>
        return asked
    let begun ← monotonicMs
    let call := (Linger.App.Serve.remote.request 2 method params).toUTF8
    let wrote ← talk.command.writeBy call ((answerMs "initialize").map (begun + ·))
    let written := 0 < wrote.count call.size
    if wrote matches .late _ then
      return ← overdue talk method written
    talk.hangUp
    match
      ← awaitAnswer talk [hello] ((answerMs method).map (begun + ·)) (deadMs method) pending with
    | .answered kept =>
      finish talk kept
    | .overdue =>
      overdue talk method written
    | .silent =>
      return { ← overdue talk method written with dead := true }
  catch err =>
    talk.stop
    throw err

def stream (transport : Linger.Target.Remote.Transport) (terminal : Bool) (client name : String)
    (read : IO (Option ByteArray)) (answerMs : String → Option Nat) : IO Asked := do
  let talk ←
    match ← start transport terminal with
    | .ok talk =>
      pure talk
    | .error errors =>
      return { heard := .silent, errors }
  try
    let hello ←
      match ← greet talk client "session/send" answerMs with
      | .ok hello =>
        pure hello
      | .error asked =>
        return asked
    let mut last : List ExactJSON.Value := [hello]
    let mut sent := false
    let mut written := false
    repeat
      let chunk ← read
      if chunk.isNone && sent then
        break
      let bytes := chunk.getD ByteArray.empty
      if bytes.isEmpty && chunk.isSome then
        continue
      sent := true
      let sending ← monotonicMs
      let due := (answerMs "session/send").map (sending + ·)
      let line :=
        (Linger.App.Serve.remote.request 2 "session/send"
            (Sending.json { data := Base64.encode bytes.toList, name })).toUTF8
      let wrote ← talk.command.writeBy line due
      written := written || 0 < wrote.count line.size
      if wrote matches .late _ then
        return ← overdue talk "session/send" written
      let answered ←
        match ← answerTo talk 2 due with
        | .ok (some answered) =>
          pure answered
        | .ok none =>
          return ← finish talk [hello]
        | .error () =>
          return ← overdue talk "session/send" written
      last := [hello, answered]
      unless Linger.App.Serve.remote.heard last 0 matches .answered .done _ do
        break
      if chunk.isNone then
        break
    finish talk last
  catch err =>
    talk.stop
    throw err

structure Bridge where
  fd : UInt32
  line : UInt32
  join : IO (Asked × Nat)

structure Asks where
  woken : UInt32
  each : (Option Id → List Handed → IO Unit) → IO Unit
  replied : Id → Except ExactJSON.RPC.Error ExactJSON.Value → IO Unit

def astray : String := "linger serve on the host answered out of turn"

def lost : String := "connection to the host lost"

private structure Asked.Control where
  number : Nat
  asker : Id

private def tell (ours : UInt32) (messages : List Linger.Session.Wire.Msg) : IO Unit := do
  try
    writeAll ours (ByteArray.mk (messages.flatMap Linger.Session.wire.encode).toArray)
  catch _ =>
    pure ()

private def relayDown (talk : Talk) (ours letIn : UInt32) (id : Id) (updates : String)
    (down : ExactJSON.Value → IO (List Linger.Session.Wire.Msg))
    (final : IO.Ref (Option (Except ExactJSON.RPC.Error ExactJSON.Value))) (asks : Option Asks)
    (awaited : IO.Ref (List Asked.Control)) : IO Unit := do
  let talk :=
    { talk with lines := ← IO.mkRef (← talk.lines.swap (Linger.App.Serve.remote.hostStart, [])) }
  let mut ended := false
  let mut strayed := false
  let over : IO Unit := discard <| (shutWrite letIn).toBaseIO
  repeat
    let some line ← talk.line | break
    if strayed then
      continue
    let read :=
      (readLine line).bind fun message =>
        if
            (ExactJSON.RPC.response? message).isSome ||
              (ExactJSON.RPC.notification? message).isSome then
          some message
        else none
    let some message := read |
      if asks.isSome then
        strayed := true
        unless ended do
          tell ours [.err astray.toUTF8.toList]
          ended := true
          over
      continue
    let response := ExactJSON.RPC.response? message
    if let some asks := asks then
      if let some (answering, answer) := response then
        if answering != id then
          let taken ←
            awaited.modifyGet fun waiting =>
                let (answered, rest) := waiting.partition (answering == .integer ·.number)
                (answered.head?, rest)
          match taken with
          | some { asker, .. } =>
            asks.replied asker answer
          | none =>
            strayed := true
            unless ended do
              tell ours [.err astray.toUTF8.toList]
              ended := true
              over
          continue
    let answer : Option (Except ExactJSON.RPC.Error ExactJSON.Value) :=
      match response with
      | some (answering, answer) => if answering == id then some answer else none
      | none =>
        (ExactJSON.RPC.notification? message).bind fun (method, params) =>
          if method == updates then (member? "closed" params).map Except.ok else none
    let frames ← down message
    if !frames.isEmpty && !ended then
      tell ours frames
      if frames.any Linger.Session.Wire.Msg.ends then
        final.set answer
        ended := true
        over
    if !ended && response.any (·.1 == id) then
      discard <| (writeAll letIn (ByteArray.mk #[1])).toBaseIO
  over
  unless ended do
    tell ours [.err lost.toUTF8.toList]

private def relayUp (talk : Talk) (ours keys entry : UInt32) (id : Id)
    (up : Linger.Session.Wire.Msg → List String) (asks : Option Asks)
    (awaited : IO.Ref (List Asked.Control)) (held : IO.Ref Linger.App.Serve.relay.S) : IO Unit := do
  let mut dec : Linger.Session.Wire.Decoder := Linger.Session.wire.start
  let next ← IO.mkRef 3
  let taking ← IO.mkRef true
  let say (line : String) : IO Bool := do
    let whole ← talk.say line
    unless whole do
      taking.set false
    return whole
  let feed (event : Relay.Event) : IO Unit := held.modify (Linger.App.Serve.relay.step · event)
  let forward (asker : Option Id) (handed : List Handed) : IO Unit := do
    for handed in handed do
      let number ← next.modifyGet fun n => (n, n + 1)
      if let some asker := asker then
        awaited.modify (· ++ [{ number, asker }])
      discard <| say (Linger.App.Serve.remote.forwarded id asker.isSome number handed)
  let pump : IO Unit := do
    repeat
      let some bytes := Linger.App.Serve.relay.next (← held.get) | break
      let whole ← say (Linger.App.Serve.remote.forwarded id false (← next.get) (.type bytes))
      feed (if whole then .wrote else .stopped)
  try
    let mut size : Option String := none
    let mut entered := false
    let mut conversing := true
    let mut typing := true
    while
      (conversing || typing || Linger.App.Serve.relay.holds (← held.get) != 0) && (← taking.get) do
      let reads := Linger.App.Serve.relay.reads (← held.get)
      let line := if typing then keys else closedFd
      let typed := if reads then POLLIN else 0
      let awaits := if entered then (asks.map (·.woken)).getD closedFd else entry
      let revs ←
        poll #[if conversing then ours else closedFd, awaits, line] #[POLLIN, POLLIN, typed] (-1)
      if typing && revs[2]! != 0 then
        let bytes ←
          if reads then
            try
              read keys (USize.ofNat Linger.Session.Wire.inputChunk)
            catch _ =>
              pure none
          else
            pure none
        match bytes with
        | none =>
          typing := false
          feed .left
        | some bytes =>
          unless bytes.isEmpty do
            feed (.typed bytes.toList)
            pump
      if revs[1]! != 0 then
        if entered then
          if let some asks := asks then
            asks.each forward
        else
          let came ←
            try
              read entry 1
            catch _ =>
              pure none
          if (came.getD .empty).isEmpty then
            break
          entered := true
          feed .admitted
          pump
          for line in size.toList do
            discard <| say line
          size := none
          if let some asks := asks then
            asks.each forward
      if revs[0]! != 0 then
        let bytes ←
          try
            read ours 65536
          catch _ =>
            pure none
        let (decoder, messages) := Linger.Session.wire.feed dec (bytes.getD .empty).toList
        dec := decoder
        if Linger.Session.wire.failed dec then
          break
        conversing := bytes.isSome
        for message in messages do
          let lines := up message
          let now := if entered then lines.length else if message matches .attach .. then 1 else 0
          for line in lines.take now do
            discard <| say line
          size := (lines.drop now).head? <|> size
    if entered then
      if let some asks := asks then
        asks.each forward
    discard <| say (Linger.App.Serve.remote.leave id (← next.get))
    talk.hangUp
  finally
    feed .stopped
    discard <| (shutWrite keys).toBaseIO

private def bridgeWith (transport : Linger.Target.Remote.Transport) (terminal : Bool)
    (client method : String) (opening : List String) (updates : String)
    (down : ExactJSON.Value → IO (List Linger.Session.Wire.Msg))
    (up : Linger.Session.Wire.Msg → List String) (asks : Option Asks)
    (answerMs : String → Option Nat) : IO (Except Asked Bridge) := do
  let talk ←
    match ← start transport terminal with
    | .ok talk =>
      pure talk
    | .error errors =>
      return .error { heard := .silent, errors }
  try
    let hello ←
      match ← greet talk client method answerMs with
      | .ok hello =>
        pure hello
      | .error asked =>
        return .error asked
    for line in opening do
      discard <| talk.say line
    let ends ← IO.mkRef ([] : List UInt32)
    let pair : IO (UInt32 × UInt32) := do
      let (one, other) ← socketPair
      ends.modify ([one, other] ++ ·)
      return (one, other)
    let (ours, theirs, keys, line, entry, letIn) ←
      try
        let (ours, theirs) ← pair
        let (keys, line) ← pair
        let (entry, letIn) ← pair
        setNonblock theirs
        setNonblock line
        pure (ours, theirs, keys, line, entry, letIn)
      catch err =>
        for fd in ← ends.get do
          close fd
        throw err
    let closes : IO Unit := do
      for fd in [ours, keys, entry, letIn] do
        close fd
    let leaves : IO Unit := do
      close theirs
      close line
    let id : Id := .integer 2
    let final ← IO.mkRef (none : Option (Except ExactJSON.RPC.Error ExactJSON.Value))
    let awaited ← IO.mkRef ([] : List Asked.Control)
    let held ← IO.mkRef Linger.App.Serve.relay.start
    let down ←
      try
        Os.Shell.dedicated "the relay from the host"
            (relayDown talk ours letIn id updates down final asks awaited)
      catch err =>
        closes
        leaves
        throw err
    let up ←
      try
        Os.Shell.dedicated "the relay to the host"
            (relayUp talk ours keys entry id up asks awaited held)
      catch err =>
        talk.stop
        leaves
        discard <| IO.wait down
        closes
        throw err
    let join : IO (Asked × Nat) := do
      let letGo := (← monotonicMs) + endMs
      while !(← IO.hasFinished up) do
        unless ← nap letGo 20 do
          talk.stop
          break
      discard <| IO.wait up
      let mut unsent := Linger.App.Serve.relay.unsent (← held.get)
      repeat
        let revs ← poll #[keys] #[POLLIN] 0
        if revs[0]! &&& POLLIN == 0 then
          break
        let some bytes := (← (read keys 65536).toBaseIO).toOption.join | break
        if bytes.isEmpty then
          break
        unsent := unsent + bytes.size
      let deadline := (← monotonicMs) + endMs
      while !(← IO.hasFinished down) do
        unless ← nap deadline 20 do
          talk.stop
          break
      discard <| IO.wait down
      closes
      let status ← talk.finish
      let answered :=
        match ← final.get with
        | some answer => [hello, ExactJSON.RPC.response id answer]
        | none => [hello]
      return ({ heard := Linger.App.Serve.remote.heard answered status,
                errors := errorLines (← talk.errors) },
          unsent)
    return .ok { fd := theirs, line, join }
  catch err =>
    talk.stop
    throw err

def bridge (transport : Linger.Target.Remote.Transport) (terminal : Bool) (client name : String)
    (command : List String) (asks : Option Asks) (answerMs : String → Option Nat) :
    IO (Except Asked Bridge) :=
  bridgeWith transport terminal client "session/attach" [] "session/output"
    (fun message => pure (Linger.App.Serve.remote.relay (.integer 2) message))
    (Linger.App.Serve.remote.up (.integer 2) name command) asks answerMs

def tableBridge (transport : Linger.Target.Remote.Transport) (terminal : Bool)
    (client name : String) (readOnly : Bool) (looks : Serve.Table.Look → IO Unit)
    (asks : Option Asks) (answerMs : String → Option Nat) : IO (Except Asked Bridge) := do
  let held ← IO.mkRef (none : Option Serve.Table.Grid)
  bridgeWith transport terminal client "session/table"
      [Linger.App.Serve.remote.tabling name readOnly] "session/table/changed"
      (fun message => do
        let (look, frames) := Linger.App.Serve.remote.tableRelay (.integer 2) (← held.get) message
        if let some look := look then
          held.set (some look.grid)
          looks look
        return frames)
      (Linger.App.Serve.remote.noted (.integer 2)) asks answerMs

end Linger.App.Remote
