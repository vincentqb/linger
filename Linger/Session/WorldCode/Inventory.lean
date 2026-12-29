module

import Os.WorldCode
public import Linger.Session.CoreCode
public import Linger.Session.CoreCode.Buf -- shake: keep (the compiler unfolds `queue.B` publicly)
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

/-! # Linger.Session.Shell.Inventory — which local sessions exist, and in what state

What a daemon's `info` answers, which is what every look at a session reads: one session's for a
command that asks its daemon for something (`meet`), which asks until a look tells something of the
daemon, and once for a look a process takes holding a lock (`lookFor`); and a listing's, one info
conversation per live socket under an absolute deadline, a bounded number at once, each asked again
while it tells nothing, and a failed-connect socket removed only under its name lock; then each
checkpoint whose name no live session confirmed. A summary reads what a daemon saw in its end
record, and does not ask it, only on proof that its session has not ended. The listing, the prompt
summary, `ls NAME` and `ls --resurrect` all read sessions through this module. -/

namespace Linger.Session.Shell.Inventory

open Os.Shell

/-- Bound on accumulated `infoReply` bytes, independent of the request deadline.
A peer exceeding the producer's policy has not supplied a usable answer. -/
abbrev infoReplyCap : Nat := Linger.Session.infoReplyCap

/-- Why an info conversation gave no answer when its wait ended first: the daemon's silence. -/
private def infoSilent : String := "no reply completed before the wait for it ended"

/-- An info conversation's reading so far: the decoder of what its daemon wrote, the bytes of the
answer it gathered, and how many bytes it read once its window had passed. -/
private structure Reading where
  /-- The decoder of what the daemon wrote. -/
  dec : Linger.Session.Wire.Decoder := Linger.Session.wire.start
  /-- The bytes of the answer gathered so far. -/
  acc : Linger.Session.Buf.Buf := Linger.Session.queue.empty
  /-- How many bytes it read once its window had passed. -/
  lateBytes : Nat := 0

/-- What an info conversation came to so far: more to read, as it now stands, or what it came to
(`askInfo`). -/
private inductive Heard where
  /-- No answer yet: what it read so far. -/
  | more (reading : Reading)
  /-- The answer's fields, or why it gave none, with what that tells of the daemon. -/
  | finished (answer : Except (Linger.Session.Start.Look × String) (List (String × String)))

/-- The fields of an info answer's bytes once its daemon said `done`, or why they are none. -/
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

/-- What `bytes`, read of an info conversation as `r` stands, bring to it: more to read, or what it
came to, read up to the message that ends it, the daemon's `done` for its answer; `late` says that
its window had passed, so that what it reads then counts towards the reply's cap. -/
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

/-- Read what waits on the info conversation `fd`, as `r` stands, once a poll of it said that
something does: what that brings (`Reading.feed`), `none` when the read found nothing, and a
connection lost, `lost`, when the read fails or finds the connection closed. -/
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

/-- Read the answer of a daemon asked for its `info` on the connection `fd`, waiting for it as
`waiting` waits. A wait its caller bounds ends the waiting and not the reading: once it has ended,
the reader reads what waits, however many reads that takes, and waits for nothing more, so that how
late it looks changes when it answers, never what. What it reads then is at most the reply's cap and
one frame more, so a peer that keeps writing cannot extend it. Only `done` completes an answer; a
failed prefix is never returned as info. What the conversation came to: the answer's fields, or why
it gave none, with what that tells of the daemon (`Start.Look`): a connection lost before an answer
completed, `lost`, as one whose read or write failed; no answer before the wait ended, `silent`; the
daemon's telling how its session ended first, `ending`; and any other answer, which is no answer
this linger reads, `refused`. -/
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

/-- One connected info conversation: ask the daemon on `fd` for its `info`, and read its answer as
`readAnswer` does, waiting for it as `waiting` waits; a connection lost, `lost`, when the ask cannot
be written. -/
def askInfo (fd : UInt32) (waiting : Client.Waiting) :
    IO (Except (Linger.Session.Start.Look × String) (List (String × String))) := do
  try
    Client.sendMsg fd .info
  catch err =>
    return .error (.lost, toString err)
  readAnswer fd waiting

/-- What one ask of the `info` of the daemon that answers for the session `id`, on a connection of
its own, waited for until `stopAt`, heard of it (`askInfo`): its answer, `answered`, or what the
conversation that gave none tells; and of a connect that fails, the look its failure comes to
(`Process.unreached`): `busy` when a process listens on the socket with its queue of connections
full, as a stopped daemon's fills, and `absent` when no daemon takes the connection. For a look a
process takes while it holds a lock, which others wait for: a command that asks a session's daemon
for something looks until a look tells something of it (`meet`). -/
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

/-- What a command met at a session's socket (`meet`). -/
inductive Met where
  /-- Its daemon answered `info` with these fields on this connection, which the command asks for
  the rest and then closes. -/
  | answered (fd : UInt32) (fields : List (String × String))
  /-- Its daemon answered what is no answer this linger reads, as `why` says. -/
  | refused (why : String)
  /-- No daemon answers for the session: nothing takes a connection there, or its daemon told how
  the session ended before it answered. -/
  | gone
  /-- The wait ended first: its caller's deadline passed, or whoever asked has left. -/
  | left

/-- **Meet the daemon of the session `id`** before asking it for anything: connect to its socket and
ask the daemon for its `info`, again while a look tells nothing of it (`Process.again`), its
connection lost, its queue of connections full or no answer yet, waiting as `waiting` waits,
`askAgainMs` from one ask to the next. A command asks for the rest on the connection on which the
daemon answered, so that nothing it asks waits in the queue of a daemon that answers nobody, as one
SIGSTOP stopped, to be done once whoever asked has left; and it takes no daemon that is slow, or
that it lost, for one that is not there. -/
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

/-- `Client.reach` to a session a listing named, whose spelling needs no check. -/
private def connectListed (n : Paths.Listed) : IO (Except Os.Connect.Failure UInt32) := do
  unixConnect (← n.socketPath) true

/-- Maximum simultaneous local overview queries. -/
private abbrev localQueryLimit : Nat := 32

/-- One info conversation of a listing under way: its session's position in the listing, its
connection and what it read so far. -/
private structure Asking where
  /-- Its session's position in the listing. -/
  index : Nat
  /-- Its connection. -/
  fd : UInt32
  /-- What it read so far. -/
  reading : Reading := {}

/-- What a listing's info conversation that came to `answer` gives: the answer's fields, or a
failure that says why it gave none. -/
private def given (answer : Except (Linger.Session.Start.Look × String) (List (String × String))) :
    Option (Except IO.Error (List (String × String))) :=
  match answer with
  | .ok fields => some (.ok fields)
  | .error (_, why) => some (.error (IO.userError why))

/-- The info conversations of a listing's sessions against one deadline, `localQueryLimit` at a
time, all in this thread, which starts none: each round opens connections, one nonblocking try each,
while there is room and time, and asks each its daemon's `info`; then it polls every conversation
under way, the set frozen for the round, until something waits on one, a session it has room for is
due to be asked again or the deadline passes, and reads what waits on each as one conversation reads
it (`askInfo`), ending those that came to something. A session whose look told nothing of its
daemon, its connection lost or its queue of connections full (`Process.again`), is asked again
`askAgainMs` later, until the deadline, so that a daemon that ends as the listing asks it is listed
as it is, and not as live. `none` of a session whose socket no daemon listens on, so that its caller
may take the socket for a dead session's, for a summary as for a listing: a socket that refuses is
one its session's holder closed and has yet to remove, as much as one a dead daemon left, and only
the name's lock tells them apart. One that was not heard by the deadline is an unavailable one, as
its failure says. Results keep their positions in `names`; every connection is closed, even on
error. -/
private def queryInfos (names : Array Paths.Listed) (deadline : Nat) :
    IO (Array (Option (Except IO.Error (List (String × String))))) := do
  let unknown := some (.error (IO.userError "overview deadline reached"))
  let unavailable := some (.error (IO.userError "overview connection unavailable"))
  let mut results := Array.replicate names.size unknown
  -- the connections open, which a `finally` closes, and which sees no `let mut` the loop changes
  let held ← IO.mkRef (#[] : Array UInt32)
  let mut asking : Array Asking := #[]
  let mut next := 0
  -- the sessions whose looks told nothing, to ask again from the time beside them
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
      -- none under way: every session was heard, or the deadline passed first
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

/-- Remove a failed-connect socket, and before it the keyboard and the notification socket beside
it, which are the same dead session's, so that none is left where no socket leads a listing to it:
only while holding its name lock, which another process may hold while it reads, so it is tried
again until `deadline`, the listing's (`Paths.Listed.withLockBy`). `false` means another owner holds
the lock then or the probe itself failed; both fail closed. With the sockets gone, its name's lock
files go too when nothing else names it (`Paths.Listed.withSessionLock`). -/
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

/-- Let go of the locks of every name with a lock file but no socket, checkpoint or end record,
which deletes their files (`Paths.Listed.withSessionLock`), as a crash may have left them; a name
another process holds keeps its lock files. -/
private def sweepLocks (named : List String) : IO Unit := do
  for listed in ← Paths.listLockNames do
    unless named.contains listed.name do
      try
        listed.withSessionLock (pure ())
      catch _ =>
        pure ()

/-- A saved session's listing row and the fields it adds, from reading its name's end record, as
linger's store lists one (`Session.Record.savedRow`, `saved_listed`), of what `Record.load` gave,
and of the first bytes of its checkpoint (`head`), none unless given: a read that threw, which
tells nothing of what is there, lists it unknown. -/
def savedRow (record : Except IO.Error (Option (List UInt8))) (head : List UInt8 := []) :
    Linger.Display.Listing.Row × List (String × String) :=
  Linger.Session.store.savedRow
    (match record with
    | .error err => .failed (toString err)
    | .ok bytes => Os.Found.ofOption bytes)
    head

/-- The first bytes of the checkpoint of a session a listing named, at most
`Checkpoint.askedSpan` of them, which say when its daemon asked for it (`Store.asked`), read
without the rest of it (`Os.Shell.readHeadFound`): none where there is no checkpoint or its read
failed, so that the listing says no time it could not read. -/
private def ckptHead (listed : Paths.Listed) : IO (List UInt8) := do
  try
    match ← Os.Shell.readHeadFound (← listed.ckptPath) Linger.Session.Checkpoint.askedSpan with
    | .found bytes =>
      return bytes.data.toList
    | .missing | .failed _ =>
      return []
  catch _ =>
    return []

/-- Whether the holder of a session a listing named listens for its program's notifications, which
proves that the session has not ended: a holder stops listening as its session ends, before anyone
is told (`Holding.hush`). The connect wakes nobody: a datagram socket takes none, and the system
says so, with a failure that is neither the refusal of a socket its holder closed nor the absence of
one that is gone, or that the session never had. A path too long to name a socket fails as an open
socket does and names none, so the path must be there as well. A holder that a build before 625
started listens until it ends, and proves nothing by it. -/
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

/-- What a session's end record says its daemon saw, so that a summary need not wake it; `none`
leaves the summary to ask, which is always right. The record is trusted only on proof that its
session has not ended (`unhushed`) and while a daemon holds the name, and it is read last, after
both, so that what it says was true at some instant of this call: of the session that gave the
proof, which had not ended then, or of one that took the name since, which lands a record of its own
before it listens (`Daemon.serve`). Read first, it would list a session that began under the name
between the looks with what the one before it showed. It keeps no lock, so that nobody waits for
the name behind its read: it asks whether one is held, a reader's until `deadline`, the summary's
(`Paths.Listed.heldBy`), and one still held then is taken for the daemon's. -/
private def publishedSeen (listed : Paths.Listed) (deadline : Nat) :
    IO (Option Linger.Session.Seen) := do
  unless ← unhushed listed do
    return none
  unless ← listed.heldBy deadline do
    return none
  return (← (Record.loadListed listed).toBaseIO).toOption.bind
      (·.bind Linger.Session.store.published)

/-- What a read of the name record of a session a listing named finds now
(`Os.Shell.readFound`, `Names.recordOf`): its bytes, no record only where the system says that none
is there, or why the read failed. -/
private def recordListed (n : Paths.Listed) : IO (Os.Found (List UInt8)) := do
  match ← Os.Shell.readFound (← n.namePath) with
  | .found bytes =>
    return .found bytes.data.toList
  | .missing =>
    return .missing
  | .failed why =>
    return .failed why

/-- How long a listing waits for the daemons it asks, all of them together: two seconds, after
which a daemon that has not answered is listed live with its status unknown, a provisional view
the next listing replaces, never a verdict. -/
def listingMs : Nat := 2000

/-- Common local snapshot for the listing and prompt. Concurrent queries share one deadline,
`stopAt`, or `waitMs` from now with none (`listingMs` for a listing); unqueried peers stay unknown.
The IDs come from the directories, so no path here needs a spelling check, and each row is named as
its ID shows in the names table, read once, as a command reads its name (`Names.shownOf`), never by
the ID; an ID no name leads to is not listed, nor one whose key its name record leads elsewhere. A
saved session is listed as linger's store lists what a read of its end record found and the first
bytes of its checkpoint (`Session.Record.savedRow`, `saved_listed`), both read while holding its ID,
which another process may hold while it reads, so its locks are tried again until the deadline its
daemons share (`Paths.Listed.withSessionLockBy`), and one still held then is listed live with its
status unknown. A session whose daemon tells that it ended (`Session.Record.told`), as it does until
its last writes land, is listed by the end record they leave, as a saved session is, where they keep
its checkpoint; one they keep none of has no row, and its name and end record come beside the rows.
The description an import gave shows only while the session's name is its ID, so a rename ends it.
With `statusOnly`, as for a summary, a row carries only its status, and a live session whose end
record says what its daemon saw is read from the record without waking the daemon
(`rowStatus_published`), on proof that it has not ended (`publishedSeen`), with when its ask began,
when the record dates it (`Linger.Display.Alert.startFields`). With `only`, just the rows of the
names it holds. A live row whose daemon answered carries `reach` only as the caller words it of that
answer, how the caller reaches the daemon, never as the daemon gave it. It writes nothing: a listing
of every session tidies the state directory once its rows are shown (`tidy`).

With `view`, as a summary and an attached client's sample are, it keeps nobody's name while it
reads, so that no command on a session waits behind a view of it, and removes no socket: it asks
whether another process holds the ID (`Paths.Listed.heldBy`), lists such a session live with its
status unknown, and reads of any other the end record alone, no checkpoint. Each file it reads is
whole at any instant, put in its place by a rename or a link of a file already written
(`Os.Shell.placeFile`): an end record, a name record and a names entry. A session that resumes
between the look and the read is listed by the record read, its last ending or, running by then,
resumable, and one discarded there resumable, until the next view. -/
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
  -- names in the listings' order, as people read them, `w2` before `w10` (`Listings.before`)
  let sockets :=
    (Linger.Display.View.byName Linger.Display.listing.before (·.2)
        (← named (← Paths.listSocketNames))).toArray
  -- the description an import gave says what the session was called until it is renamed: a session
  -- whose name is not its ID shows none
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
  -- how the caller reaches a daemon that answered, never what the daemon gave as `reach`
  let reached := fun (info : List (String × String)) =>
    info.filter (·.1 != "reach") ++ ((reach info).map (("reach", ·))).toList
  let mut confirmedLive : List String := []
  let mut rows : List (List (String × String)) := []
  -- the rows of the sessions no daemon runs, by name, and the sessions that ended and left nothing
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
        -- Failed connect while another process owns (or may own) the ID: keep
        -- the rendezvous path and list the identity as live/unknown.
        confirmedLive := confirmedLive ++ [listed.name]
        rows := rows ++ [liveRow listed name []]
  -- read once the daemons were asked: one that is gone by then made its last writes before
  for (listed, name) in ← named (← Paths.listCkptNames) do
    if !confirmedLive.contains listed.name then
      -- Another runtime directory may share this checkpoint namespace.
      -- A busy or unreadable lock cannot establish that the session is offline: one another
      -- process holds is tried again until the listing's deadline, as its daemons are asked
      let found : IO (Os.Found (List UInt8)) := do
        try
          Record.foundListed listed
        catch err =>
          return .failed (toString err)
      -- the checkpoint's first bytes, read under the same lock, say when its daemon asked for it;
      -- a view keeps no lock: it looks, then reads the record, which is whole at any instant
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

/-- **Tidy the state directory**, as a listing of every session does once its rows are shown: prune
the entries of the sessions that are not there (`Names.prune`), sweep the files of each session no
name leads to and give each orphan whose records are there its name back (`Names.sweep`), giving
`told` what the sweep tells, the orphans whose records it keeps and cannot re-link, the entries its
re-links placed, the writes that failed or that it did not start and the names entries it could
not read, and then let go of the locks of every ID with no socket, checkpoint or end record that
is none of `named`, the IDs of the names table the listing loaded, which deletes their lock files
(`sweepLocks`). That table may be older than a name made since, and is read no more for this: it
only spares the IDs it names an attempt at their locks, since a lock file goes only where, holding
the ID's locks, no record and no entry leads to the ID, as the release reads them then
(`Locks.release`). It throws nothing. -/
def tidy (named : List String) (told : Names.Told → IO Unit := fun _ => pure ()) : IO Unit := do
  try
    Names.prune
    told (← Names.sweep)
    let kept := (← Paths.listSocketNames) ++ (← Paths.listCkptNames) ++ (← Paths.listRecordNames)
    sweepLocks (kept.map (·.name) ++ named)
  catch _ =>
    pure ()

end Linger.Session.Shell.Inventory
