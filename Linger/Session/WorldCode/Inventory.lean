module

import Os.WorldCode
public import Linger.Session.CoreCode
public import Linger.Session.CoreCode.Buf -- shake: keep (the compiler unfolds `queue.B` publicly)
import Linger.Session.WorldCode.Client
import Linger.Session.WorldCode.Paths
public import Linger.Session.WorldCode.Names
import Linger.Session.WorldCode.Record
import Linger.Display.CoreCode.Alert
import Linger.Display.CoreCode.Listing
public import Linger.Display.CoreSpec
import Linger.Display.CoreCode.View
import Linger.Session.CoreCode.Names
import Linger.Session.CoreCode.Machine
import Linger.Session.CoreCode.Process

public section

/-! # Linger.Session.Shell.Inventory — which local sessions exist, and in what state

One info conversation per live socket under an absolute deadline, a bounded number at once,
and a failed-connect socket removed only under its name lock; then each checkpoint whose
name no live session confirmed. A summary asks only the daemons whose end record does not say
what they saw. The listing, the prompt summary, `ls NAME` and `ls --resurrect` all read
sessions through this module. -/

namespace Linger.Session.Shell.Inventory

open Os.Shell

/-- Bound on accumulated `infoReply` bytes, independent of the request deadline.
A peer exceeding the producer's policy has not supplied a usable answer. -/
abbrev infoReplyCap : Nat := Linger.Session.infoReplyCap

/-- Why `readInfo` failed when the daemon completed no answer within the window: its silence, which
a caller may tell from every other failure, each of which the daemon's answer brought about. -/
def infoSilent : String := "no reply completed within the info deadline"

/-- One connected info conversation, bounded by an absolute request window, which ends the wait
and not the reading: once it has passed, the reader reads what waits, however many reads that
takes, and waits for nothing more, so that how late it looks changes when it answers, never what.
What it reads after the window is at most the reply's cap and one frame more, so a peer that
keeps writing cannot extend it. Only `done` completes an answer; a failed prefix is never
returned as info. The answer is read as this linger names its fields (`Wire.named`): a daemon an
earlier linger started names its wire level `protocol`, which an attach, a watch, a listing and
`serve`'s records read as its `wire`. With no window, the window is the process's `replyMs`, the
hang bound (`patient`), as for `upgrade` and `rename`, which refuse a daemon that does not answer
within it. What the conversation came to: the answer's fields, or why it gave none, with what that
tells of the daemon (`Start.Look`): a connection lost before an answer completed, `lost`, as one
whose read or write failed; no answer within the window, `silent` (`infoSilent`); the daemon's
telling how its session ended first, `ending`; and any other answer, which is no answer this linger
reads, `refused`. -/
def askInfo (fd : UInt32) (stopAt : Option Nat := none) :
    IO (Except (Linger.Session.Start.Look × String) (List (String × String))) := do
  try
    Client.sendMsg fd .info
  catch err =>
    return .error (.lost, toString err)
  let deadline := stopAt.getD ((← monotonicMs) + Linger.Session.process.replyMs)
  let mut dec : Linger.Session.Wire.Decoder := Linger.Session.wire.start
  let mut acc : Linger.Session.Buf.Buf := Linger.Session.queue.empty
  let mut go := true
  -- what the reader has read since the window passed
  let mut lateBytes := 0
  while go do
    let now ← monotonicMs
    let late := now ≥ deadline
    if late && lateBytes > infoReplyCap + Linger.Session.Wire.maxPayload then
      break
    let revs ← poll #[fd] #[POLLIN] (Int32.ofNat (min 100 (deadline - now)))
    if revs[0]! == 0 then
      if late then
        break
      continue
    let read? ← (read fd 65536).toBaseIO
    match read? with
    | .error err =>
      return .error (.lost, toString err)
    | .ok none =>
      return .error (.lost, "connection lost before info completed")
    | .ok (some bs) =>
      if bs.isEmpty then
        if late then
          break
        continue
      if late then
        lateBytes := lateBytes + bs.size
      let (dec', msgs) := Linger.Session.wire.feed dec bs.toList
      dec := dec'
      if Linger.Session.wire.failed dec then
        return .error (.refused, "invalid response from daemon")
      else
        for m in msgs do
          if !go then
            continue
          match m with
          | .infoReply payload =>
            let (next, dropped) :=
              Linger.Session.queue.offer infoReplyCap acc (ByteArray.mk payload.toArray)
            if dropped then
              return .error (.refused, "info reply exceeds the byte limit")
            acc := next
          | .done =>
            go := false
          | .err payload =>
            return .error (.refused, Client.replyText "info request refused" payload)
          | .ended outcome =>
            let ending := Client.Ending.outcome outcome
            return .error (.ending, s!"session ended before info completed ({ending.describe})")
          | .saved signal =>
            let ending := Client.Ending.saved signal
            return .error (.ending, s!"session ended before info completed ({ending.describe})")
          | .exited status =>
            return .error (.ending, s!"session ended before info completed (status {status})")
          | _ =>
            return .error (.refused, "unexpected response to info")
  if go then
    return .error (.silent, infoSilent)
  let some txt :=
    String.fromUTF8?
      (Linger.Session.queue.pending acc) | return .error (.refused, "invalid UTF-8 in info reply")
  let fields? : Option (List (String × String)) :=
    (txt.splitOn "\n").filter (· != "") |>.mapM fun line =>
      match line.splitOn "\t" with
      | [k, v] => some (k, v)
      | _ => none
  let some fields := fields? | return .error (.refused, "invalid info record")
  return .ok (Linger.Session.wire.named fields)

/-- `askInfo`'s answer, or, when it gave none, a failure that says why. -/
def readInfo (fd : UInt32) (stopAt : Option Nat := none) : IO (List (String × String)) := do
  match ← askInfo fd stopAt with
  | .ok fields =>
    return fields
  | .error (_, why) =>
    throw (IO.userError why)

/-- What one ask of a daemon's `info` on the connection `fd`, within the window that ends at
`stopAt`, heard of it (`askInfo`): its answer, `answered`, or what the conversation that gave none
tells. -/
def lookAt (fd : UInt32) (stopAt : Option Nat := none) : IO Linger.Session.Start.Look := do
  match ← askInfo fd stopAt with
  | .ok fields =>
    return .answered fields
  | .error (look, _) =>
    return look

/-- What one ask of the `info` of the daemon that answers for the session `id`, on a connection of
its own, within the window that ends at `stopAt`, heard of it (`lookAt`), and of a connect that
fails, the look its failure comes to (`Process.unreached`): `busy` when a process listens on the
socket with its queue of connections full, as a stopped daemon's fills, and `absent` when no daemon
takes the connection. -/
def lookFor (id : String) (stopAt : Nat) : IO Linger.Session.Start.Look := do
  match ← Client.reach id with
  | .error failure =>
    return Linger.Session.process.unreached failure
  | .ok fd =>
    try
      lookAt fd (some stopAt)
    finally
      close fd

/-- One info conversation over a connection `connect` opens, nonblocking, with one try; `none` when
it opens none and the look its failure comes to (`Process.unreached`) is heard as no daemon's
(`Process.heard`), so that its caller may take the socket for a dead session's. A failure heard
otherwise, as a busy listener's, whose queue of connections is full, is an unavailable connection,
as every failure is when `retainUnavailable` and the conversation has a deadline. -/
private def queryWith (connect : IO (Except Os.Connect.Failure UInt32)) (stopAt : Option Nat)
    (retainUnavailable : Bool) : IO (Option (Except IO.Error (List (String × String)))) := do
  if let some deadline := stopAt then
    if (← monotonicMs) ≥ deadline then
      return some (.error (IO.userError "overview deadline reached"))
  match ← connect with
  | .error failure =>
    let heard := Linger.Session.process.heard (Linger.Session.process.unreached failure)
    if stopAt.isSome && retainUnavailable || heard != some .nobody then
      return some (.error (IO.userError "overview connection unavailable"))
    return none
  | .ok fd =>
    try
      let info ← (readInfo fd stopAt).toBaseIO
      return some info
    finally
      close fd

/-- Keep connection absence separate from an info failure: listing must retain
a connected peer, while `get` must report its unanswered request. -/
def queryInfo (name : String) (stopAt : Option Nat := none) (retainUnavailable : Bool := true) :
    IO (Option (Except IO.Error (List (String × String)))) :=
  queryWith (Client.reach name) stopAt retainUnavailable

/-- `Client.reach` to a session a listing named, whose spelling needs no check. -/
private def connectListed (n : Paths.Listed) : IO (Except Os.Connect.Failure UInt32) := do
  unixConnect (← n.socketPath) true

/-- Maximum simultaneous local overview queries. -/
private abbrev localQueryLimit : Nat := 32

/-- Bounded socket conversations run against the same deadline, and the caller sleeps until one
ends. Results retain their input positions; every started task is joined, even on error. -/
private def queryInfos (names : Array Paths.Listed) (deadline : Nat) (retainUnavailable : Bool) :
    IO (Array (Option (Except IO.Error (List (String × String))))) := do
  let unknown := some (.error (IO.userError "overview deadline reached"))
  let mut results := Array.replicate names.size unknown
  let pending ←
    IO.mkRef
        (#[] :
          Array (Nat × Task (Except IO.Error (Option (Except IO.Error (List (String × String)))))))
  let mut next := 0
  try
    while next < names.size || !(← pending.get).isEmpty do
      while
        next < names.size && (← pending.get).size < localQueryLimit && (← monotonicMs) < deadline do
        let index := next
        let some listed := names[index]? | break
        let task ←
          IO.asTask (queryWith (connectListed listed) (some deadline) retainUnavailable)
              Task.Priority.dedicated
        pending.modify (·.push (index, task))
        next := next + 1
      let mut running := #[]
      for (index, task) in ← pending.get do
        if ← IO.hasFinished task then
          let result ← IO.wait task
          results :=
            results.set! index
              (match result with
              | .ok info => info
              | .error e => some (.error e))
        else
          running := running.push (index, task)
      pending.set running
      if running.isEmpty && (← monotonicMs) ≥ deadline then
        break
      -- sleep until a query ends: each ends by the shared deadline
      match running.toList.map (·.2) with
      | [] =>
        pure ()
      | first :: rest =>
        discard <| IO.waitAny (first :: rest)
    return results
  finally
    for (_, task) in ← pending.get do
      discard <| IO.wait task

/-- Remove a failed-connect socket, and the notification socket beside it, only while holding its
name lock, which another process may hold while it reads, so it is tried again until `deadline`,
the listing's (`Paths.Listed.withLockBy`). `false` means another owner holds the lock then or the
probe itself failed; both fail closed. With the sockets gone, its name's lock files go too when
nothing else names it (`Paths.Listed.withSessionLock`). -/
private def removeStaleSocket (n : Paths.Listed) (deadline : Nat) : IO Bool := do
  try
    n.withLockBy deadline do
        try
          IO.FS.removeFile (← n.socketPath)
        catch _ =>
          pure ()
        -- the notification socket beside it is the same dead session's
        try
          IO.FS.removeFile (← n.notifyPath)
        catch _ =>
          pure ()
    try
      n.withSessionLock (pure ())
    catch _ =>
      pure ()
    return true
  catch _ =>
    return false

/-- Let go of the locks of every name with a lock file but no socket, checkpoint or end record,
which deletes their files (`Paths.Listed.withSessionLock`), as a crash or an older linger may
have left them; a name another process holds keeps its lock files. -/
private def sweepLocks (named : List String) : IO Unit := do
  for listed in ← Paths.listLockNames do
    unless named.contains listed.name do
      try
        listed.withSessionLock (pure ())
      catch _ =>
        pure ()

/-- A saved session's listing row and the fields it adds, from reading its name's end record:
ended, with the status a shell reports and how its program ended (`Session.outcomeFields`), when
the record says that its program exited by itself; resumable, with how its program ended, when a
signal linger did not send ended it or linger did not see how it ended
(`Session.Outcome.interrupts`), as an attach then resumes it; unknown when the record cannot be
read; resumable, with the signal that stopped its daemon (`Session.endingFields`), when a signal
to its daemon saved it; otherwise resumable, as a session interrupted before its program ended,
or saved before end records existed. -/
def savedRow (record : Except IO.Error (Option (List UInt8))) :
    Linger.Display.Listing.Row × List (String × String) :=
  match record with
  | .error _ => (.broken, [])
  | .ok bytes =>
    match bytes.bind Linger.Session.Record.decode with
    | some (.ended outcome) =>
      (if outcome.interrupts then .stale else .ended outcome.status.toNat,
        Linger.Session.impl.outcomeFields outcome)
    | some (.saved signal) => (.stale, Linger.Session.impl.endingFields (.saved signal))
    | _ => (.stale, [])

/-- What a session's end record says its daemon saw, while that daemon holds the name, so a
summary need not wake it; `none` leaves the summary to ask. A name lock held by a daemon is one that
holds the name, which wrote the record: one that ended said so in it before giving the name up.
Another process may hold the lock while it reads, so it is tried again until `deadline`, the
summary's (`Paths.Listed.withLockBy`), and one still held then is taken for the daemon's. -/
private def publishedSeen (listed : Paths.Listed) (deadline : Nat) :
    IO (Option Linger.Session.Seen) := do
  let some seen :=
    (← (Record.loadListed listed).toBaseIO).toOption.bind
      (·.bind Linger.Session.store.published) | return none
  let free ←
    try
      listed.withLockBy deadline (pure true)
    catch _ =>
      pure false
  return if free then none else some seen

/-- How long a listing waits for the daemons it asks, all of them together: two seconds, after
which a daemon that has not answered is listed live with its status unknown, a provisional view
the next listing replaces, never a verdict. -/
def listingMs : Nat := 2000

/-- Common local snapshot for the listing and prompt. Concurrent queries share one deadline,
`stopAt`, or `waitMs` from now with none (`listingMs` for a listing); unqueried peers stay unknown.
The IDs come from the directories, so no path here needs a spelling check, and each row is named as
its ID shows in the names table, read once (`Names.nameOf`), never by the ID; an ID no name leads to
is not listed. A saved session is listed as its end record says (`savedRow`), read while holding its
ID, which another process may hold while it reads, so its locks are tried again until the deadline
its daemons share (`Paths.Listed.withSessionLockBy`), and one still held then is listed live with
its status unknown. A description an older linger saved shows only while the session's name is its
ID, so a rename ends it. With `statusOnly`, as for a summary, a row carries only its status, and a
live session whose end record says what its daemon saw is read from the record without waking the
daemon (`rowStatus_published`), with when its ask began, when the record dates it
(`Linger.Display.Alert.startFields`). With `only`, just the rows of the names it holds. A live row
whose daemon answered carries `reach` only as the caller words it of that answer, how the caller
reaches the daemon, never as the daemon gave it. A listing of every row also prunes the entries of
the sessions that are not there (`Names.prune`), sweeps the files of each session no name leads to
(`Names.sweep`), giving `told` what the sweep tells, the orphans whose records it keeps and the
names entries it could not read, and then lets go of the locks of every ID nothing names, which
deletes their lock files (`sweepLocks`). -/
def localRows (stopAt : Option Nat := none) (statusOnly : Bool := false)
    (only : Option (List String) := none)
    (reach : List (String × String) → Option String := fun _ => none) (waitMs : Nat := listingMs)
    (told : Names.Told → IO Unit := fun _ => pure ()) : IO (List (List (String × String))) := do
  let deadline := stopAt.getD ((← monotonicMs) + waitMs)
  let table ← Names.load
  let named (ids : List Paths.Listed) : List (Paths.Listed × String) :=
    ids.filterMap fun listed =>
      (Linger.Session.names.nameOf table listed.name).bind fun name =>
        if only.all (·.contains name) then some (listed, name) else none
  -- names in the listings' order, as people read them, `w2` before `w10` (`Listings.before`)
  let sockets :=
    (Linger.Display.View.byName Linger.Display.listing.before (·.2)
        (named (← Paths.listSocketNames))).toArray
  let ckpts :=
    Linger.Display.View.byName Linger.Display.listing.before (·.2) (named (← Paths.listCkptNames))
  -- a description an older linger saved says what the session was called until it was renamed:
  -- a session whose name is not its ID shows none
  let liveRow := fun (listed : Paths.Listed) name info =>
    Linger.Display.listing.rowFields name
        (if listed.name == name then info else info.filter (·.1 != "description")) ++
      ("state", "live") ::
        Linger.Display.Listing.statusFields (Linger.Display.listing.rowStatus (.live info))
  -- how the caller reaches a daemon that answered, never what the daemon gave as `reach`
  let reached := fun (info : List (String × String)) =>
    info.filter (·.1 != "reach") ++ ((reach info).map (("reach", ·))).toList
  let mut confirmedLive : List String := []
  let mut rows : List (List (String × String)) := []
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
  let infos ← queryInfos (asked.map (·.1)) deadline stopAt.isSome
  for ((listed, name), result) in asked.zip infos do
    match result with
    | some info =>
      confirmedLive := confirmedLive ++ [listed.name]
      rows := rows ++ [liveRow listed name ((info.toOption.map reached).getD [])]
    | none =>
      if !(← removeStaleSocket listed deadline) then
        -- Failed connect while another process owns (or may own) the ID: keep
        -- the rendezvous path and list the identity as live/unknown.
        confirmedLive := confirmedLive ++ [listed.name]
        rows := rows ++ [liveRow listed name []]
  for (listed, name) in ckpts do
    if !confirmedLive.contains listed.name then
      -- Another runtime directory may share this checkpoint namespace.
      -- A busy or unreadable lock cannot establish that the session is offline: one another
      -- process holds is tried again until the listing's deadline, as its daemons are asked
      let record ←
        try
          listed.withSessionLockBy deadline (some <$> (Record.loadListed listed).toBaseIO)
        catch _ =>
          pure none
      let savedFields := fun (row : Linger.Display.Listing.Row) extra =>
        Linger.Display.listing.rowFields name
          (("state", "resumable") ::
              Linger.Display.Listing.statusFields (Linger.Display.listing.rowStatus row) ++
            extra)
      rows :=
        rows ++
          [match record with
            | none => liveRow listed name []
            | some loaded =>
              let (row, ending) := savedRow loaded
              savedFields row ending]
  if only.isNone && !statusOnly then
    Names.prune
    told (← Names.sweep)
    let kept := (← Paths.listSocketNames) ++ (← Paths.listCkptNames) ++ (← Paths.listRecordNames)
    sweepLocks (kept.map (·.name) ++ table.map (·.2))
  return rows

end Linger.Session.Shell.Inventory
