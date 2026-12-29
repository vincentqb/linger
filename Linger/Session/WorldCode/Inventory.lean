module

import Os.WorldCode
public import Linger.Session.CoreCode
public import Linger.Session.CoreCode.Buf -- shake: keep
public import Linger.Session.WorldCode.Client
import Linger.Session.WorldCode.Paths
public import Linger.Session.WorldCode.Names
import Linger.Session.WorldCode.Record
import Linger.Display.CoreCode.Alert
import Linger.Display.CoreCode.Listing
public import Linger.Display.CoreSpec
import Linger.Display.CoreCode.View
import Linger.Session.CoreCode.Process

public section

namespace Linger.Session.Shell.Inventory

open Os.Shell

abbrev infoReplyCap : Nat := Linger.Session.infoReplyCap

private def infoSilent : String := "no reply completed before the wait for it ended"

private structure Reading where
  dec : Linger.Session.Wire.Decoder := Linger.Session.wire.start
  acc : Linger.Session.Buf.Buf := Linger.Session.queue.empty
  lateBytes : Nat := 0

private inductive Heard where
  | more (reading : Reading)
  | finished (answer : Except (Linger.Session.Start.Look × String) (List (String × String)))

private def answerOf (acc : Linger.Session.Buf.Buf) :
    Except (Linger.Session.Start.Look × String) (List (String × String)) :=
  Id.run do
    let some txt :=
      String.fromUTF8?
        (Linger.Session.queue.pending acc) | return .error (.refused, "invalid UTF-8 in info reply")
    let fields? : Option (List (String × String)) :=
      (txt.splitOn "\n").filter (· != "") |>.mapM fun line =>
        match line.splitOn "\t" with
        | [k, v] => some (k, v)
        | _ => none
    let some fields := fields? | return .error (.refused, "invalid info record")
    return .ok fields

private def Reading.feed (r : Reading) (bytes : ByteArray) (late : Bool) : Heard :=
  Id.run do
    let lateBytes := if late then r.lateBytes + bytes.size else r.lateBytes
    let (dec, msgs) := Linger.Session.wire.feed r.dec bytes.toList
    if Linger.Session.wire.failed dec then
      return .finished (.error (.refused, "invalid response from daemon"))
    let mut acc := r.acc
    for m in msgs do
      match m with
      | .infoReply payload =>
        let (next, dropped) :=
          Linger.Session.queue.offer infoReplyCap acc (ByteArray.mk payload.toArray)
        if dropped then
          return .finished (.error (.refused, "info reply exceeds the byte limit"))
        acc := next
      | .done =>
        return .finished (answerOf acc)
      | .err payload =>
        return .finished (.error (.refused, Client.replyText "info request refused" payload))
      | .ended outcome =>
        let ending := Client.Ending.outcome outcome
        return .finished
            (.error (.ending, s!"session ended before info completed ({ending.describe})"))
      | .saved signal =>
        let ending := Client.Ending.saved signal
        return .finished
            (.error (.ending, s!"session ended before info completed ({ending.describe})"))
      | _ =>
        return .finished (.error (.refused, "unexpected response to info"))
    return .more { dec, acc, lateBytes }

private def Reading.look (r : Reading) (fd : UInt32) (late : Bool) : IO (Option Heard) := do
  match ← (read fd 65536).toBaseIO with
  | .error err =>
    return some (.finished (.error (.lost, toString err)))
  | .ok none =>
    return some (.finished (.error (.lost, "connection lost before info completed")))
  | .ok (some bs) =>
    if bs.isEmpty then
      return none
    return some (r.feed bs late)

private def readAnswer (fd : UInt32) (waiting : Client.Waiting) :
    IO (Except (Linger.Session.Start.Look × String) (List (String × String))) := do
  let mut reading : Reading := {}
  repeat
    let late := waiting.stopAt.any (· ≤ (← monotonicMs))
    if late && reading.lateBytes > infoReplyCap + Linger.Session.Wire.maxPayload then
      break
    unless ← waiting.ready fd POLLIN do
      break
    match ← reading.look fd late with
    | none =>
      if late then
        break
    | some (.more next) =>
      reading := next
    | some (.finished answer) =>
      return answer
  return .error (.silent, infoSilent)

def askInfo (fd : UInt32) (waiting : Client.Waiting) :
    IO (Except (Linger.Session.Start.Look × String) (List (String × String))) := do
  try
    Client.sendMsg fd .info
  catch err =>
    return .error (.lost, toString err)
  readAnswer fd waiting

def lookFor (id : String) (stopAt : Nat) : IO Linger.Session.Start.Look := do
  match ← Client.reach id with
  | .error failure =>
    return Linger.Session.process.unreached failure
  | .ok fd =>
    try
      match ← askInfo fd (← Client.Waiting.quietly (some stopAt) (some id)) with
      | .ok fields =>
        return .answered fields
      | .error (look, _) =>
        return look
    finally
      close fd

inductive Met where
  | answered (fd : UInt32) (fields : List (String × String))
  | refused (why : String)
  | gone
  | left

def meet (id : String) (waiting : Client.Waiting) : IO Met := do
  waiting.renew
  repeat
    match ← Client.reach id with
    | .error failure =>
      unless Linger.Session.process.again (Linger.Session.process.unreached failure) do
        return .gone
    | .ok fd =>
      let asked ←
        try
          askInfo fd waiting
        catch err =>
          close fd
          throw err
      match asked with
      | .ok fields =>
        return .answered fd fields
      | .error (look, why) =>
        close fd
        unless Linger.Session.process.again look do
          return if Linger.Session.process.heard look == some .live then .refused why else .gone
    unless ← waiting.again do
      return .left
  return .gone

private def connectListed (n : Paths.Listed) : IO (Except Os.Connect.Failure UInt32) := do
  unixConnect (← n.socketPath) true

private abbrev localQueryLimit : Nat := 32

private structure Asking where
  index : Nat
  fd : UInt32
  reading : Reading := {}

private def given (answer : Except (Linger.Session.Start.Look × String) (List (String × String))) :
    Option (Except IO.Error (List (String × String))) :=
  match answer with
  | .ok fields => some (.ok fields)
  | .error (_, why) => some (.error (IO.userError why))

private def queryInfos (names : Array Paths.Listed) (deadline : Nat) :
    IO (Array (Option (Except IO.Error (List (String × String))))) := do
  let unknown := some (.error (IO.userError "overview deadline reached"))
  let unavailable := some (.error (IO.userError "overview connection unavailable"))
  let mut results := Array.replicate names.size unknown
  let held ← IO.mkRef (#[] : Array UInt32)
  let mut asking : Array Asking := #[]
  let mut next := 0
  let mut again : List (Nat × Nat) := []
  try
    while next < names.size || !asking.isEmpty || !again.isEmpty do
      while asking.size < localQueryLimit && (← monotonicMs) < deadline do
        let now ← monotonicMs
        let mut index := next
        if next < names.size then
          next := next + 1
        else
          let some (first, _) := again.find? (·.2 ≤ now) | break
          index := first
          again := again.filter (·.1 != first)
        let some listed := names[index]? | break
        match ← connectListed listed with
        | .error failure =>
          let look := Linger.Session.process.unreached failure
          if Linger.Session.process.again look then
            again := again ++ [(index, now + Client.askAgainMs)]
          results :=
            results.set! index
              (if Linger.Session.process.heard look != some .nobody then unavailable else none)
        | .ok fd =>
          held.modify (·.push fd)
          match ← (Client.sendMsg fd .info).toBaseIO with
          | .error err =>
            results := results.set! index (given (.error (.lost, toString err)))
            again := again ++ [(index, now + Client.askAgainMs)]
            held.modify (·.filter (· != fd))
            close fd
          | .ok () =>
            asking := asking.push { index, fd }
      let now ← monotonicMs
      let late := now ≥ deadline
      if asking.isEmpty && (again.isEmpty || late) then
        break
      let due := if asking.size < localQueryLimit then again.map (·.2) else []
      let fds := asking.map (·.fd)
      let left := due.foldl min deadline - now
      let revs ← poll fds (fds.map fun _ => POLLIN) (Int32.ofNat (min 0x7FFFFFFF left))
      let mut still : Array Asking := #[]
      let mut ended : Array UInt32 := #[]
      for i in [0:asking.size] do
        let some a := asking[i]? | continue
        let ready := revs[i]?.getD 0
        let mut heard : Option Heard := none
        if late && a.reading.lateBytes > infoReplyCap + Linger.Session.Wire.maxPayload then
          heard := some (.finished (.error (.silent, infoSilent)))
        else if ready == 0 then
          if late then
            heard := some (.finished (.error (.silent, infoSilent)))
        else
          match ← a.reading.look a.fd late with
          | none =>
            if late then
              heard := some (.finished (.error (.silent, infoSilent)))
          | some told =>
            heard := some told
        match heard with
        | some (.finished answer) =>
          results := results.set! a.index (given answer)
          if let .error (look, _) := answer then
            if Linger.Session.process.again look then
              again := again ++ [(a.index, now + Client.askAgainMs)]
          ended := ended.push a.fd
        | some (.more reading) =>
          still := still.push { a with reading }
        | none =>
          still := still.push a
      asking := still
      held.set (still.map (·.fd))
      for fd in ended do
        close fd
    return results
  finally
    for fd in ← held.get do
      close fd

private def removeStaleSocket (n : Paths.Listed) (deadline : Nat) : IO Bool := do
  try
    n.withLockBy deadline do
        for path in [← n.keysPath, ← n.notifyPath, ← n.socketPath] do
          discard <| (IO.FS.removeFile path).toBaseIO
    try
      n.withSessionLock (pure ())
    catch _ =>
      pure ()
    return true
  catch _ =>
    return false

private def sweepLocks (named : List String) : IO Unit := do
  for listed in ← Paths.listLockNames do
    unless named.contains listed.name do
      try
        listed.withSessionLock (pure ())
      catch _ =>
        pure ()

def savedRow (record : Except IO.Error (Option (List UInt8))) (head : List UInt8 := []) :
    Linger.Display.Listing.Row × List (String × String) :=
  Linger.Session.store.savedRow
    (match record with
    | .error err => .failed (toString err)
    | .ok bytes => Os.Found.ofOption bytes)
    head

private def ckptHead (listed : Paths.Listed) : IO (List UInt8) := do
  try
    match ← Os.Shell.readHeadFound (← listed.ckptPath) Linger.Session.Checkpoint.askedSpan with
    | .found bytes =>
      return bytes.data.toList
    | .missing | .failed _ =>
      return []
  catch _ =>
    return []

private def unhushed (listed : Paths.Listed) : IO Bool := do
  let path ← listed.notifyPath
  match ← (unixConnect path true).toBaseIO with
  | .ok (.error .failed) =>
    System.FilePath.pathExists path
  | .ok (.ok fd) =>
    close fd
    return false
  | _ =>
    return false

private def publishedSeen (listed : Paths.Listed) (deadline : Nat) :
    IO (Option Linger.Session.Seen) := do
  unless ← unhushed listed do
    return none
  unless ← listed.heldBy deadline do
    return none
  return (← (Record.loadListed listed).toBaseIO).toOption.bind
      (·.bind Linger.Session.store.published)

private def recordListed (n : Paths.Listed) : IO (Os.Found (List UInt8)) := do
  match ← Os.Shell.readFound (← n.namePath) with
  | .found bytes =>
    return .found bytes.data.toList
  | .missing =>
    return .missing
  | .failed why =>
    return .failed why

def listingMs : Nat := 2000

def localRows (stopAt : Option Nat := none) (statusOnly : Bool := false)
    (only : Option (List String) := none)
    (reach : List (String × String) → Option String := fun _ => none) (waitMs : Nat := listingMs)
    (view : Bool := statusOnly) :
    IO (List (List (String × String)) × List (String × Linger.Session.Record)) := do
  let deadline := stopAt.getD ((← monotonicMs) + waitMs)
  let table ← Names.read
  let named (ids : List Paths.Listed) : IO (List (Paths.Listed × String)) :=
    ids.filterMapM fun listed => do
      let some name ← Names.shownOf table listed.name (recordListed listed) | return none
      return if only.all (·.contains name) then some (listed, name) else none
  let sockets :=
    (Linger.Display.View.byName Linger.Display.listing.before (·.2)
        (← named (← Paths.listSocketNames))).toArray
  let liveRow := fun (listed : Paths.Listed) name info =>
    Linger.Display.listing.rowFields name
        (if listed.name == name then info else info.filter (·.1 != "description")) ++
      ("state", "live") ::
        Linger.Display.Listing.statusFields (Linger.Display.listing.rowStatus (.live info))
  let savedFields := fun name (row, ending) =>
    Linger.Display.listing.rowFields name
      (("state", "resumable") ::
          Linger.Display.Listing.statusFields (Linger.Display.listing.rowStatus row) ++
        ending)
  let reached := fun (info : List (String × String)) =>
    info.filter (·.1 != "reach") ++ ((reach info).map (("reach", ·))).toList
  let mut confirmedLive : List String := []
  let mut rows : List (List (String × String)) := []
  let mut saved : List (String × List (String × String)) := []
  let mut gone : List (String × Linger.Session.Record) := []
  let mut asked := sockets
  if statusOnly then
    asked := #[]
    for (listed, name) in sockets do
      match ← publishedSeen listed deadline with
      | some seen =>
        confirmedLive := confirmedLive ++ [listed.name]
        let row :=
          Linger.Display.Listing.Row.published seen.progress seen.running seen.unseen seen.asks
        rows :=
          rows ++
            [Linger.Display.listing.rowFields name
                (("state", "live") ::
                  (Linger.Display.Listing.statusFields (Linger.Display.listing.rowStatus row) ++
                    Linger.Display.Alert.startFields seen.askedAt))]
      | none =>
        asked := asked.push (listed, name)
  let infos ← queryInfos (asked.map (·.1)) deadline
  for ((listed, name), result) in asked.zip infos do
    match result with
    | some info =>
      confirmedLive := confirmedLive ++ [listed.name]
      match info.toOption.bind Linger.Session.store.told with
      | none =>
        rows := rows ++ [liveRow listed name ((info.toOption.map reached).getD [])]
      | some (record, true) =>
        let ending := Linger.Session.store.writeRecord record
        let row := Linger.Session.store.savedRow (.found ending) []
        saved := saved ++ [(name, savedFields name row)]
      | some (record, false) =>
        gone := gone ++ [(name, record)]
    | none =>
      let owned ←
        if view then
          listed.heldBy deadline
        else
          (!·) <$> removeStaleSocket listed deadline
      if owned then
        confirmedLive := confirmedLive ++ [listed.name]
        rows := rows ++ [liveRow listed name []]
  for (listed, name) in ← named (← Paths.listCkptNames) do
    if !confirmedLive.contains listed.name then
      let found : IO (Os.Found (List UInt8)) := do
        try
          Record.foundListed listed
        catch err =>
          return .failed (toString err)
      let record ←
        if view then
          if ← listed.heldBy deadline then
            pure none
          else
            let found ← found
            pure (some (found, []))
        else
          try
            listed.withSessionLockBy deadline do
                let found ← found
                return some (found, ← ckptHead listed)
          catch _ =>
            pure none
      saved :=
        saved ++
          [(name,
              match record with
              | none => liveRow listed name []
              | some (loaded, head) =>
                savedFields name (Linger.Session.store.savedRow loaded head))]
  return (rows ++ (Linger.Display.View.byName Linger.Display.listing.before (·.1) saved).map (·.2),
      gone)

def tidy (named : List String) (told : Names.Told → IO Unit := fun _ => pure ()) : IO Unit := do
  try
    Names.prune
    told (← Names.sweep)
    let kept := (← Paths.listSocketNames) ++ (← Paths.listCkptNames) ++ (← Paths.listRecordNames)
    sweepLocks (kept.map (·.name) ++ named)
  catch _ =>
    pure ()

end Linger.Session.Shell.Inventory
