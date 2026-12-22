module

public import Linger.Selector.CoreSpec
public import Linger.Os.CoreSpec
import Linger.Selector.CoreCode.Picker
import Os.WorldCode
import Terminal.CoreCode.Title
import Os.WorldCode.Command
import Linger.Display.CoreCode.Listing
import Std.Data.HashMap.Basic
import Linger.Display.CoreCode.Status
import Input.CoreCode
import Linger.Os.CoreCode.Env

public section

/-! Terminal executor for the session selector. Selection and decoding
are pure tool modules; this module owns terminal lifetime and subprocesses. -/

namespace Linger.Selector.Shell

open Os.Shell

/-- How one selection visit ended. -/
inductive Choice where
  /-- An accepted row's exact target, existing or new, with the snapshot displayed
  when it was accepted, its targets in the order the visit showed them. -/
  | attach (target : String) (snapshot : Linger.Selector.Picker.Snapshot)
  /-- Cancellation by key, or the end of terminal input. -/
  | cancel
  /-- A listing exited nonzero, with its exit status and standard error. -/
  | failed (status : UInt32) (stderr : String)
  /-- A watched signal, with this number, ended the visit, which handed the terminal back first,
  as a cancellation does. -/
  | stopped (signal : UInt8)
  /-- The visit refused before it took the terminal, for this reason: it has no terminal to draw
  on, or one that takes no escape sequences. -/
  | refused (why : String)

/-- What the chooser says as it refuses on a terminal that takes no escape sequences, which TERM
names `dumb` (`choose`): the chooser draws its rows with them, and `linger ls` lists the sessions
without any. -/
def needsEscapes : String :=
  "the chooser needs a terminal that takes escape sequences, and TERM=dumb names one that takes \
    none (use `linger ls` to list sessions)"

/-- Each listed target's status, read once per listing in one pass over its records: a record's
`status` says its target's state and its `attention` its attention, as `Picker.rowOf` reads them.
A target without a state is unknown, and one without an attention has none. -/
private def statusesOf (snapshot : Linger.Selector.Picker.Snapshot) :
    Std.HashMap String Linger.Display.Status.Status :=
  Id.run do
    let mut statuses := {}
    for record in snapshot.records do
      if let some target := record.lookup "name" then
        if !statuses.contains target then
          statuses :=
            statuses.insert target
              { state := Linger.Display.status.ofName ((record.lookup "status").getD "")
                attention :=
                  Linger.Display.status.ofAttentionName ((record.lookup "attention").getD "") }
    return statuses

/-- How long, in milliseconds, the chooser waits for the rest of a key's sequence, as readline and
fzf wait: once this has passed since its last read with no byte after, it takes what the decoder
holds as it stands (`Input.flush`), an ESC alone outside a paste as the Escape key and any other
unfinished sequence there as nothing. Inside a paste nothing waits (`Input.pending`): the decoder
keeps what it holds until the end marker comes, however long that takes, as readline does. -/
def escapeMs : Nat := 150

/-- Own raw mode and at most one listing for one selection visit. Keys always
act on the displayed snapshot, which is returned on acceptance; a completed
replacement is applied afterward and rendered before polling again. A listing runs the words
`list` gives, of every session as records, the remote hosts' too when it is given true: the
command line's own (`Linger.App.Commands.chooserList`), which `main` hands it.
A read-only visit has no creation choice. The first listing is cancellable too.
A native visit queries remote hosts only when remote rows are due (`fetch_follows_events`): when
it opens, and at once after the refresh key, or once the listing running then ends. Its other
listings, one each second, list local rows alone and keep the remote rows the last remote query
reported, and the header says how long before the latest listing that query started
(`Picker.ageParts`), so the age changes as those listings repaint, with no timer of its own. The
first frame, the first after each resize SIGWINCH tells, one that ended at the size it began at
too, since the terminal may have changed its screen as it resized, or, where SIGWINCH is not
heard, after a change of the terminal's size (`Os.Shell.Resizes`), and the first after the
refresh key, which clears and redraws the screen as Ctrl-L does in a line editor, paint every
row; after that a change writes
only the rows it changed (`Picker.update`). The rows are in `View.sort`'s order when the visit
opens, at once on the refresh key and again after the listing it starts; any other listing keeps
the rows shown where they are, a new row last (`Picker.relist`). A row whose daemon did not answer a
listing, which the listing before it showed, shows what it showed (`Picker.hold`), so that load
never moves a row nor clears its mark. The visit enters with the rows of
the view it returns from, `left`, where they were, and the cursor on `focus`, the session it
returns from or the one it was opened inside, while the listing has it (`Picker.enter`). Native listings get a cooperative stop so they can
retire the transports' isolated groups. Once `heard` says which watched signal came, the visit
ends on the cancellation's path, as `stopped` with that signal. -/
def choose (executable : String) (list : Bool → Array String) (readOnly : Bool := false)
    (heard : IO (Option UInt8) := pure none) (left : List String := [])
    (focus : Option String := none) : IO Choice := do
  let terminal := (← stdinIsTty) && (← (← IO.getStdout).isTty)
  unless terminal do
    return .refused "the picker needs terminal input and output"
  let term ← IO.getEnv "TERM"
  unless Linger.Os.Env.escapes terminal term do
    return .refused needsEscapes
  let pending ← IO.mkRef (none : Option Os.Shell.Command.Job)
  let paint :=
    Linger.Display.Listing.Paint.of (Linger.Os.Env.escapes terminal term)
      (Linger.Os.Env.withColor terminal (← IO.getEnv "NO_COLOR") term)
  let home ← accountHome
  let saved ← termRaw stdinFd
  let sizes ← resizes
  try
    writeAll stdoutFd (ByteArray.mk Linger.Selector.impl.enterAnsi.toArray)
    writeAll stdoutFd (ByteArray.mk (Terminal.Title.ansi "linger").toArray)
    let fds := #[stdinFd]
    let events := #[POLLIN]
    let mut state := Linger.Selector.Picker.init [] !readOnly
    let mut snapshot : Linger.Selector.Picker.Snapshot := {}
    let mut statuses : Std.HashMap String Linger.Display.Status.Status := {}
    let mut loaded := false
    let mut decoder := Input.init
    let mut lastInput ← monotonicMs
    let mut nextListing := 0
    let mut full := true
    let mut lastFull : Linger.Selector.Picker.Snapshot := {}
    -- the latest listing's rows as the chooser shows them, before `~` replaces the home directory
    let mut held : Linger.Selector.Picker.Snapshot := {}
    let mut remoteDue := true
    -- when the running listing started, when the one that listed the remote rows shown did, and
    -- how many seconds before the latest listing that was
    let mut started := 0
    let mut fetched : Option Nat := none
    let mut remoteAge : Option Nat := none
    let mut size := (0, 0)
    let mut shown : Option (List (List UInt8)) := none
    let mut dirty := true
    -- whether the next listing to start, and the running one, sort the rows again
    let mut sortNext := false
    let mut sorting := false
    -- each resize SIGWINCH tells paints every row again, at the size the terminal has by then, one
    -- that ended at the size it began at too; where SIGWINCH is not heard, a change of the
    -- terminal's size does
    while true do
      if ← sizes.came then
        shown := none
        dirty := true
      let current ← winsizeGet stdoutFd
      if dirty || !sizes.heard && current != size then
        let rows :=
          Linger.Selector.impl.frameRows state snapshot (statuses.getD · default) loaded paint false
            remoteAge current.1.toNat current.2.toNat
        let frame :=
          match shown with
          | some before =>
            if current == size then Linger.Selector.impl.update before rows
            else
              Linger.Selector.impl.frame state snapshot (statuses.getD · default) loaded paint false
                remoteAge current.1.toNat current.2.toNat
          | none =>
            Linger.Selector.impl.frame state snapshot (statuses.getD · default) loaded paint false
              remoteAge current.1.toNat current.2.toNat
        if !frame.isEmpty then
          writeAll stdoutFd (ByteArray.mk frame.toArray)
        shown := some rows
        size := current
        dirty := false
      let ready ← poll fds events 50
      if let some signal← heard then
        return .stopped signal
      let bits := ready[0]!
      if bits &&& POLLNVAL != 0 then
        throw (IO.userError "picker input descriptor became invalid")
      let mut keys : Array Linger.Selector.Key := #[]
      if bits &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0 then
        match ← read stdinFd 4096 with
        | none =>
          return .cancel
        | some bytes =>
          if !bytes.isEmpty then
            lastInput ← monotonicMs
          for byte in bytes do
            let (next, emitted) := Input.feed decoder byte
            decoder := next
            keys := keys ++ (emitted.filterMap Linger.Selector.impl.keyOf).toArray
      else if Input.pending decoder && (← monotonicMs) - lastInput ≥ escapeMs then
        let (next, emitted) := Input.flush decoder
        decoder := next
        keys := (emitted.filterMap Linger.Selector.impl.keyOf).toArray
      for key in keys do
        remoteDue := Linger.Selector.impl.fetch remoteDue (.key key)
        if key == .refresh then
          shown := none
          dirty := true
          state :=
            Linger.Selector.impl.relist state true
              (Linger.Display.listing.sort (statuses.getD · default) state.candidates)
              state.descriptions
          snapshot := snapshot.keepColumns none
          sortNext := true
        if !loaded && key == .accept then
          continue
        match Linger.Selector.impl.step state key with
        | .stay next =>
          dirty := dirty || next != state
          state := next
        | .attach target | .create target =>
          return .attach target { snapshot with candidates := state.candidates }
        | .cancel =>
          return .cancel
      if let some result← Os.Shell.Command.poll pending then
        if !Linger.Selector.impl.takes full result.exitCode then
          return .failed result.exitCode result.stderr
        let listed ← IO.ofExcept (Linger.Selector.impl.parseSnapshot result.stdout)
        if full then
          lastFull := listed
          fetched := some started
        let arrived := if full then listed else listed.withRemote lastFull
        let incoming := Linger.Selector.impl.hold held arrived ((statusesOf arrived).getD · default)
        held := incoming
        -- `incoming` shows a target whose daemon did not answer this listing as the chooser showed
        -- it (`Picker.hold`), so that the target keeps its mark and its place in a sort.
        -- what asks for someone first, as `ls` lists it (`View.sort`), when the visit opens and
        -- after the refresh key, and otherwise the rows shown where they are (`Picker.relist`);
        -- the query finds a row by its description too, and a directory under the account's home
        -- shows as `~`, as in `ls`; the remote rows' age is as of this listing, which repaints it;
        -- the columns are this listing's when the rows are sorted, and otherwise stay as they
        -- were, so they never move under the person (`Picker.Snapshot.keepColumns`)
        let incomingStatuses := statusesOf incoming
        let ordered :=
          Linger.Display.listing.sort (incomingStatuses.getD · default) incoming.candidates
        let next :=
          if loaded then Linger.Selector.impl.relist state sorting ordered incoming.descriptions
          else Linger.Selector.impl.enter state left focus ordered incoming.descriptions
        let atHome :=
          (incoming.atHome home).keepColumns (if loaded && !sorting then snapshot.layout else none)
        let now ← monotonicMs
        let age := fetched.map fun start => (now - start) / 1000
        dirty := dirty || !loaded || next != state || atHome != snapshot || age != remoteAge
        state := next
        snapshot := atHome
        statuses := incomingStatuses
        remoteAge := age
        loaded := true
        nextListing := (← monotonicMs) + 1000
      if (← pending.get).isNone && (remoteDue || (← monotonicMs) ≥ nextListing) then
        full := remoteDue
        remoteDue := Linger.Selector.impl.fetch remoteDue .list
        let args := list full
        started ← monotonicMs
        sorting := sortNext
        sortNext := false
        pending.set (some (← Os.Shell.Command.start executable args))
    return .cancel
  finally
    sizes.stop
    try
      try
        writeAll stdoutFd (ByteArray.mk Linger.Selector.impl.exitAnsi.toArray)
        writeAll stdoutFd (ByteArray.mk (Terminal.Title.ansi "").toArray)
      finally
        termRestore stdinFd saved
    finally
      Os.Shell.Command.stop pending 1000

/-- The name the session with an ID shows now, if any: how the chooser reads the ID that
`LINGER_SESSION` holds. -/
abbrev Lookup : Type := String → IO (Option String)

/-- Execute either selected row through attach, after terminal restoration. Every attach
exit returns to a fresh listing, which shows the view the visit left, the session attached to
selected, as the first visit selects the session whose ID `LINGER_SESSION` holds, by the name
`nameOf` gives that ID now; cancellation ends the manager, answering `cancelled`. The
caller supplies one frozen absolute executable for all listing and attach children, and the words
each runs, the command line's own, which `main` hands it: `list`'s listings
(`Linger.App.Commands.chooserList`) and `attach`'s attach of the chosen target, read-only on request
(`Linger.App.Commands.chooserAttach`), which reads back as exactly that target. A listing
that fails ends the manager with the answer its exit status gives, as `ofCode` reads it: the
command line's (`Linger.App.cli.ofCode`), which `signals_standard` holds to the spec's. A visit
that refuses, with no terminal to draw on or one that takes no escape sequences, ends the manager
saying why and answering `notDone`, as an attach refuses either. A signal of
`handbackSignals` ends the manager as a cancellation does, answering `stopped` with the first that
came, even one that came while a visit handed the terminal back (`watching`): a visit hands the
terminal back first, and an attach, which owns the terminal while it runs and hears the signals
its terminal sends, first ends. -/
def run (executable : String) (nameOf : Lookup) (ofCode : UInt32 → Linger.Os.Answer)
    (list : Bool → Array String) (attach : String → Bool → Array String)
    (readOnly : Bool := false) : IO Linger.Os.Answer :=
  watching handbackSignals Linger.Os.Answer.stopped fun stops => do
    let mut left : List String := []
    let mut focus ← (Linger.Os.Env.inSession (← IO.getEnv "LINGER_SESSION")).bindM nameOf
    while true do
      match
        ←
          choose executable list (readOnly := readOnly) (heard := stops.came) (left := left)
              (focus := focus) with
      | .cancel =>
        return .cancelled
      | .stopped signal =>
        return .stopped signal
      | .failed status stderr =>
        IO.eprintln s!"linger: could not list sessions (exit {status})"
        if !stderr.isEmpty then
          IO.eprint stderr
        return ofCode status
      | .refused why =>
        IO.eprintln s!"linger: {why}"
        return .notDone
      | .attach target displayed =>
        left := displayed.candidates
        focus := some target
        let child ← IO.Process.spawn { cmd := executable, args := attach target readOnly }
        discard child.wait
        if let some signal← stops.came then
          return .stopped signal
    return .done

end Linger.Selector.Shell
