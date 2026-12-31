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

namespace Linger.Selector.Shell

open Os.Shell

inductive Choice where
  | attach (target : String) (snapshot : Linger.Selector.Picker.Snapshot)
  | cancel
  | failed (status : UInt32) (stderr : String)
  | stopped (signal : UInt8)
  | refused (why : String)

def needsEscapes : String :=
  "the chooser needs a terminal that takes escape sequences, and TERM=dumb names one that takes \
    none (use `linger ls` to list sessions)"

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

def escapeMs : Nat := 150

def choose (executable : String) (list : Bool → Array String) (readOnly : Bool := false)
    (heard : IO (Option UInt8) := pure none) (left : List String := [])
    (focus : Option String := none) : IO Choice := do
  let terminal := (← stdinIsTty) && (← (← IO.getStdout).isTty)
  unless terminal do
    return .refused "the picker needs terminal input and output"
  let term ← IO.getEnv "TERM"
  unless Linger.Os.Env.escapes terminal term do
    return .refused needsEscapes
  let pending ← IO.mkRef (none : Option (Os.Shell.Command.Job String))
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
    let mut held : Linger.Selector.Picker.Snapshot := {}
    let mut remoteDue := true
    let mut started := 0
    let mut fetched : Option Nat := none
    let mut remoteAge : Option Nat := none
    let mut size := (0, 0)
    let mut shown : Option (List (List UInt8)) := none
    let mut dirty := true
    let mut sortNext := false
    let mut sorting := false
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
        let incomingStatuses := statusesOf incoming
        let ordered :=
          Linger.Display.listing.sort (incomingStatuses.getD · default) incoming.candidates
        let atHome :=
          (incoming.atHome home).keepColumns (if loaded && !sorting then snapshot.layout else none)
        let descriptions := Linger.Selector.impl.descriptions atHome
        let next :=
          if loaded then Linger.Selector.impl.relist state sorting ordered descriptions
          else Linger.Selector.impl.enter state left focus ordered descriptions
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
        pending.set (some (← Os.Shell.Command.start executable args (Os.Shell.Command.text none)))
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

abbrev Lookup : Type := String → IO (Option String)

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
