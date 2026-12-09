module

public import Linger.App.CoreCode.Client
public import Linger.Import.CoreCode.Resurrect
public import Linger.Session.CoreCode
public import Linger.Session.CoreCode.Process
public import Linger.Session.CoreCode.Checkpoint
public import Linger.Session.CoreCode.Handoff
public import Os.WorldSpec
public import Linger.Session.WorldSpec
public import Linger.Session.CoreSpec
public import Linger.Session.CoreCode.Machine
public import Linger.App.CoreSpec.Session
public import Terminal.CoreCode.Replay
public import Terminal.CoreSpec
import all Linger.App.Proofs.Api
import all Linger.App.Proofs.Capture
import all Linger.App.Proofs.Client
import all Linger.App.Proofs.Commands
import all Linger.App.Proofs.Entry
import all Linger.App.Proofs.Kill
import all Linger.App.Proofs.Recovery
import Linger.App.Proofs.Upgrade
import Std.Data.String.ToNat
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Screen
import all Linger.App.Proofs.Wait
import Linger.Display.Proofs.Clean
import all Linger.App.Proofs.Fields
import all Linger.App.Proofs.Owned
import all Linger.Display.Proofs.Alert
import all Linger.Display.Proofs.Listing
import all Linger.Display.Proofs.Status
import all Linger.Display.Proofs.View
import all Linger.Import.Proofs.Resurrect
import all Linger.Selector.Proofs.Picker
import all Linger.Selector.Proofs.Fetch
import all Linger.Display.Proofs.Title
import all Linger.Os.Proofs.Answer
import all Linger.Os.Proofs.Env
import all Os.Proofs.Wait
import Linger.Target.Proofs.Name
import Linger.Target.Proofs.Remote
import all Linger.Session.Proofs.Buf
import all Linger.Session.Proofs.Offloop
import all Linger.Session.Proofs.Present
import all Linger.Session.Proofs.Checkpoint
import all Linger.Session.Proofs.Handoff
import all Linger.Session.Proofs.Claim
import all Linger.Session.Proofs.Names
import all Linger.Session.Proofs.Driver
import all Linger.Session.Proofs.Record
import all Linger.Session.Proofs.Session
import all Linger.Session.Proofs.Start
import all Linger.Session.Proofs.Wire
public import Linger.Session.CoreCode.Record
public import Linger.Session.CoreCode.Wire
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Vt.Renderable
import all Terminal.Proofs.Render.Grid
import all Terminal.Proofs.Render.History
import all Terminal.Proofs.Render.PendingWrap
import all Terminal.Proofs.Render.Scrollback
import all Terminal.Proofs.Render.Sticky
import all Terminal.Proofs.Replay
import all Terminal.Proofs.Vt.State

/-! # Part 7 of `Challenge.lean`, recovery: the proofs of its headline theorems and their kills

`Challenge.lean` states them; each proof cites the component theorems it restates, and
`Theorems.Solution` gathers every part for `./lake comparator`. -/

public section

namespace Linger

open Linger.Display Linger.Session Linger.Target Terminal

theorem upgrade_continues (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat)
    (keeps : Os.Exec.Keeps exec) :
    App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Vt.Vt.quiet Session.impl Session.process App.client exec := App.upgrade_continues_holds keeps

/-- A world a daemon could hand over, for the kills. -/
private def someWorld : Handoff.World :=
  { listenFd := 0, ptyFd := 0, childPid := 0, signals := (0, 0), locks := [], conns := [],
    ptyIn := [], login := false, asker := 0 }

private theorem init_quiet : (Vt.Vt.init 1 1).quiesce = Vt.Vt.init 1 1 := Vt.quiesce_of_quiet rfl

private theorem upgrade_continues_rejects_rebuilt_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet State.boot Handoff.load Session.step
            (fun (s : State) (w : Handoff.World) =>
              Handoff.save (State.boot s.terminal s.fieldList []) w)
            State.terminal State.fieldList Session.infoFields State.seen State.roster State.nextTick
            State.scanner Session.process App.client exec := by
  intro h
  -- a rebuilt session saves the handoff of a session a signal ended, and would lose its ending
  have saves :=
    (h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).1
      (.boot (Vt.Vt.init 1 1) [] []) [.signal 15] someWorld
  revert saves
  decide

theorem upgrade_continues_rejects_rebuilt :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat), Os.Exec.Keeps exec → App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Vt.Vt.quiet (Session.Machine.rebuilt Session.impl) Session.process App.client exec :=
  upgrade_continues_rejects_rebuilt_parts

private theorem upgrade_continues_rejects_unconnected_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet State.boot Handoff.load Session.step Handoff.save State.terminal
            State.fieldList Session.infoFields State.seen State.roster State.nextTick State.scanner
            (Process.dropsConns Session.process)
            App.client exec := by
  intro h
  -- an exec that keeps the socket and the pty, and closes a lock
  have kept :=
    (h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).2.2.2.2.1 0
      { listenFd := 3, ptyFd := 4, childPid := 1, signals := (5, 6), locks := [7], conns := [],
        ptyIn := [], login := false, asker := 0 }
  revert kept
  decide

theorem upgrade_continues_rejects_unconnected :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat), Os.Exec.Keeps exec → App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Vt.Vt.quiet Session.impl (Process.dropsConns Session.process) App.client exec :=
  upgrade_continues_rejects_unconnected_parts

private theorem upgrade_continues_rejects_unprobed_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet State.boot Handoff.load Session.step Handoff.save State.terminal
            State.fieldList Session.infoFields State.seen State.roster State.nextTick State.scanner
            (Process.unprobed Session.process)
            App.client exec := by
  intro h
  obtain ⟨⟨_, none_some, _⟩, _⟩ :=
    ((h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).2.2.2.1 none none).1
      rfl
  cases none_some

theorem upgrade_continues_rejects_unprobed :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat), Os.Exec.Keeps exec → App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Vt.Vt.quiet Session.impl (Process.unprobed Session.process) App.client exec :=
  upgrade_continues_rejects_unprobed_parts

private theorem upgrade_continues_rejects_unasked_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet State.boot Handoff.load Session.step Handoff.save State.terminal
            State.fieldList Session.infoFields State.seen State.roster State.nextTick State.scanner
            (Process.skipsTake Session.process) App.client exec := by
  intro h
  have formatsAlone : Upgrade.skipsTake Upgrade.proceeds (some [Handoff.version]) none = true :=
    (Upgrade.proceeds_iff (some [Handoff.version]) (some true)).2 ⟨⟨_, rfl, by simp⟩, rfl⟩
  obtain ⟨_, none_true⟩ :=
    ((h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).2.2.2.1
          (some [Handoff.version]) none).1
      formatsAlone
  cases none_true

theorem upgrade_continues_rejects_unasked :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat), Os.Exec.Keeps exec → App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Vt.Vt.quiet Session.impl (Process.skipsTake Session.process) App.client exec :=
  upgrade_continues_rejects_unasked_parts

private theorem upgrade_continues_rejects_credulous_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet State.boot Handoff.load Session.step Handoff.save State.terminal
            State.fieldList Session.infoFields State.seen State.roster State.nextTick State.scanner
            (Process.takesAll Session.process) App.client exec := by
  intro h
  have empty := (h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).2.2.1 []
  simp [Process.takesAll, Upgrade.takesAll, Handoff.load_nil] at empty

theorem upgrade_continues_rejects_credulous :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat), Os.Exec.Keeps exec → App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Vt.Vt.quiet Session.impl (Process.takesAll Session.process) App.client exec :=
  upgrade_continues_rejects_credulous_parts

/-- What a daemon of this version answers of its handoff and its build, when it reports build `n`:
the format it writes, which this version reads. -/
private theorem reported (n : Nat) :
    App.Handover.Daemon.ofInfo [("handoff", Nat.repr Handoff.version), ("build", Nat.repr n)] =
      { handoff := some Handoff.version, build := some n } := by
  have other : ("build" == "handoff") = false := by decide
  simp [App.Handover.Daemon.ofInfo, List.lookup, other, Nat.toNat?_repr]

private theorem upgrade_continues_rejects_kept_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet State.boot Handoff.load Session.step Handoff.save State.terminal
            State.fieldList Session.infoFields State.seen State.roster State.nextTick State.scanner
            Session.process (App.Client.keeps App.client) exec := by
  intro h
  -- a daemon of build 0 that hands its session over to this version is left running
  have kept :=
    ((h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).2.2.2.2.2 .writable 1
          [("handoff", Nat.repr Handoff.version), ("build", Nat.repr 0)] true).1.mpr
      ⟨rfl, by
        rw [reported]; decide, by
        rw [reported]; decide⟩
  exact absurd kept (by decide)

theorem upgrade_continues_rejects_kept :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat), Os.Exec.Keeps exec → App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Vt.Vt.quiet Session.impl Session.process (App.Client.keeps App.client) exec :=
  upgrade_continues_rejects_kept_parts

private theorem upgrade_continues_rejects_equal_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet State.boot Handoff.load Session.step Handoff.save State.terminal
            State.fieldList Session.infoFields State.seen State.roster State.nextTick State.scanner
            Session.process (App.Client.anyBuild App.client) exec := by
  intro h
  -- a daemon of the attaching binary's own build would be handed over to it
  have equal :=
    ((h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).2.2.2.2.2 .writable 1
          [("handoff", Nat.repr Handoff.version), ("build", Nat.repr 1)] true).1.mp
      (by
        simp only [App.Client.anyBuild, App.Handover.anyBuild, reported]; decide)
  have older := equal.2.2
  rw [reported] at older
  exact absurd older (by decide)

theorem upgrade_continues_rejects_equal :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat), Os.Exec.Keeps exec → App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Vt.Vt.quiet Session.impl Session.process (App.Client.anyBuild App.client) exec :=
  upgrade_continues_rejects_equal_parts

private theorem upgrade_continues_rejects_watcher_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet State.boot Handoff.load Session.step Handoff.save State.terminal
            State.fieldList Session.infoFields State.seen State.roster State.nextTick State.scanner
            Session.process (App.Client.anyMode App.client) exec := by
  intro h
  -- a read-only attach would hand an older daemon over
  have watched :=
    ((h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).2.2.2.2.2 .readOnly 1
          [("handoff", Nat.repr Handoff.version), ("build", Nat.repr 0)] true).1.mp
      (by
        simp only [App.Client.anyMode, App.Handover.anyMode, reported]; decide)
  exact absurd watched.1 (by decide)

theorem upgrade_continues_rejects_watcher :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat), Os.Exec.Keeps exec → App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Vt.Vt.quiet Session.impl Session.process (App.Client.anyMode App.client) exec :=
  upgrade_continues_rejects_watcher_parts

theorem formats_round_trip (afterSave : List UInt8 → Option (List UInt8)) (kept : Record.Kept afterSave) :
    Session.FormatsRoundTrip.of Session.wire Session.impl Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  ⟨fun ms fits chunks cut => by
    rw [wire_feed, Wire.feedAll_feed]
    exact Wire.decode_encode_chunked ms (fun m hm => Wire.fits_wf m (fits m hm)) chunks cut,
    Wire.inputFrames_exact, Wire.admits_iff, Wire.named_reads, fun _ _ s _ =>
    ⟨(Session.infoFields_wire s).1, Handoff.encode_header s⟩, Handoff.decode_unknown,
    Checkpoint.loadBytes_saveBytes_live, fun _ _ loaded =>
    ⟨Checkpoint.loadBytes_decodable loaded, Checkpoint.loadBytes_resave loaded⟩,
    fun c live undescribed old format3 => by
    rw [store_load, Checkpoint.loadBytes_format3 c live old format3,
      Checkpoint.readFields_three c.fields undescribed],
    fun c live old format4 => by
    rw [store_load, Checkpoint.loadBytes_format4 c live old format4, Checkpoint.readFields_four],
    Record.reads_back kept⟩

private theorem formats_round_trip_rejects_silence_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip (Wire.Codec.silent Session.wire) State.boot Handoff.load
            Session.step Session.infoFields Handoff.encode Handoff.decode Session.store Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  intro h
  -- a file system that keeps every record whole, as the claim says, and a message sent as nothing
  have read :=
    (h some (fun _ => rfl)).1 [.done] (by simp [Wire.Msg.Fits]) [] (by simp [Wire.Codec.silent])
  exact absurd (congrArg Prod.snd read) (by simp [Wire.feedAll])

theorem formats_round_trip_rejects_silence :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → Session.FormatsRoundTrip.of (Wire.Codec.silent Session.wire) Session.impl Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_silence_parts

private theorem formats_round_trip_rejects_one_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip (Wire.Codec.uncut Session.wire) State.boot Handoff.load
            Session.step Session.infoFields Handoff.encode Handoff.decode Session.store Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  intro h
  -- typed bytes one frame over the cap, sent as one frame
  obtain ⟨_, _, _, fits⟩ := (h some (fun _ => rfl)).2.1 (List.replicate (Wire.maxPayload + 1) 0)
  have whole := fits _ (List.mem_singleton_self _)
  simp only [Wire.Msg.Fits, List.length_replicate] at whole
  omega

theorem formats_round_trip_rejects_one :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → Session.FormatsRoundTrip.of (Wire.Codec.uncut Session.wire) Session.impl Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_one_parts

private theorem formats_round_trip_rejects_any_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip (Wire.Codec.anyLevel Session.wire) State.boot Handoff.load
            Session.step Session.infoFields Handoff.encode Handoff.decode Session.store Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  intro h
  -- an attach that names no protocol level
  cases ((h some (fun _ => rfl)).2.2.1 none).1 rfl

theorem formats_round_trip_rejects_any :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → Session.FormatsRoundTrip.of (Wire.Codec.anyLevel Session.wire) Session.impl Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_any_parts

private theorem formats_round_trip_rejects_unread_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip (Wire.Codec.asSent Session.wire) State.boot Handoff.load
            Session.step Session.infoFields Handoff.encode Handoff.decode Session.store Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  intro h
  -- a reader that leaves an older daemon's field as it was still reads `protocol`
  have k := ((h some (fun _ => rfl)).2.2.2.1 [("protocol", "4")]).1
  simp [Wire.Codec.asSent] at k

theorem formats_round_trip_rejects_unread :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → Session.FormatsRoundTrip.of (Wire.Codec.asSent Session.wire) Session.impl Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_unread_parts

private theorem formats_round_trip_rejects_dropped_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip (Wire.Codec.dropsProtocol Session.wire) State.boot Handoff.load
            Session.step Session.infoFields Handoff.encode Handoff.decode Session.store Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  intro h
  -- a reader that drops an older daemon's `protocol` reads no `wire` from it
  have k := ((h some (fun _ => rfl)).2.2.2.1 [("protocol", "4")]).2.1
  simp [Wire.Codec.dropsProtocol] at k

theorem formats_round_trip_rejects_dropped :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → Session.FormatsRoundTrip.of (Wire.Codec.dropsProtocol Session.wire) Session.impl Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_dropped_parts

private theorem formats_round_trip_rejects_empty_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            (fun (_ : State) => ([] : List (String × String))) Handoff.encode Handoff.decode
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            afterSave := by
  intro h
  -- a daemon just booted, whose `info` answer lists nothing
  exact
    absurd
      ((h some (fun _ => rfl)).2.2.2.2.1 (.boot (Vt.Vt.init 1 1) [] []) []
          (State.boot (Vt.Vt.init 1 1) [] []) rfl).1
      (by simp)

theorem formats_round_trip_rejects_empty :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → Session.FormatsRoundTrip.of Session.wire (Session.Machine.unreported Session.impl) Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_empty_parts

private theorem formats_round_trip_rejects_unversioned_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.encode
            (fun (bytes : List UInt8) =>
              Handoff.decode
                (Handoff.header Handoff.version ++
                  bytes.drop (Handoff.header Handoff.version).length))
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            afterSave := by
  intro h
  -- a reader that ignores the version a handoff names reads one of format 200
  let s := State.boot (Vt.Vt.init 1 1) [] []
  let rest := (Handoff.encode s someWorld).drop (Handoff.header Handoff.version).length
  have refused := (h some (fun _ => rfl)).2.2.2.2.2.1 200 rest (by decide) (by decide)
  have dropped :
    (Handoff.header 200 ++ rest).drop (Handoff.header Handoff.version).length = rest := by
    simp [Handoff.header]
  have whole : Handoff.header Handoff.version ++ rest = Handoff.encode s someWorld := by
    simp [rest, Handoff.encode]
  dsimp only at refused
  rw [dropped, whole, Handoff.decode_encode _ _ (.init 1 1) init_quiet] at refused
  cases refused

theorem formats_round_trip_rejects_unversioned :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → Session.FormatsRoundTrip.of Session.wire (Session.Machine.unversioned Session.impl) Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_unversioned_parts

private theorem formats_round_trip_rejects_refusal_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.encode Handoff.decode
            (Checkpoint.Store.refusing Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  intro h
  -- a reader that refuses every checkpoint, a fresh screen's among them
  cases (h some (fun _ => rfl)).2.2.2.2.2.2.1 ⟨Vt.Vt.init 1 1, "", []⟩ (.init 1 1)

theorem formats_round_trip_rejects_refusal :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → Session.FormatsRoundTrip.of Session.wire Session.impl (Checkpoint.Store.refusing Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_refusal_parts

private theorem formats_round_trip_rejects_fixed_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.encode Handoff.decode
            (Checkpoint.Store.savesOnly Session.store ⟨Vt.Vt.init 1 1, "x", []⟩) Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  intro h
  -- a writer that saves one checkpoint whatever it is given, so another saved one reads as it
  have empty := Checkpoint.loadBytes_saveBytes_live ⟨Vt.Vt.init 1 1, "", []⟩ (.init 1 1)
  have other := Checkpoint.loadBytes_saveBytes_live ⟨Vt.Vt.init 1 1, "x", []⟩ (.init 1 1)
  have same := ((h some (fun _ => rfl)).2.2.2.2.2.2.2.1 _ _ empty).2.symm.trans other
  exact absurd (congrArg (Option.map Checkpoint.Ckpt.cwd) same) (by decide)

theorem formats_round_trip_rejects_fixed :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → Session.FormatsRoundTrip.of Session.wire Session.impl (Checkpoint.Store.savesOnly Session.store ⟨Vt.Vt.init 1 1, "x", []⟩) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_fixed_parts

private theorem formats_round_trip_rejects_stored_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.encode Handoff.decode
            (Checkpoint.Store.forgetsDescription Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  intro h
  -- a reader that drops the description an older record reads with
  have k :=
    (h some (fun _ => rfl)).2.2.2.2.2.2.2.2.1 ⟨Vt.Vt.init 1 1, "", [("tmux.window-title", "w")]⟩
      (.init 1 1) (by simp)
      ⟨([0x4C, 0x4E, 0x47, 0x52, 3] ++
            (Checkpoint.saveBytes
                  ⟨Vt.Vt.init 1 1, "", [("tmux.window-title", "w")]⟩).data.toList.drop
              5).toArray⟩
      (by simp [Checkpoint.Store.forgetsDescription])
  simp only [Checkpoint.Store.forgetsDescription] at k
  rw [(formats_round_trip some (fun _ => rfl)).2.2.2.2.2.2.2.2.1
      ⟨Vt.Vt.init 1 1, "", [("tmux.window-title", "w")]⟩ (.init 1 1) (by simp) _ (by simp)] at k
  simp [Checkpoint.importDescription] at k

theorem formats_round_trip_rejects_stored :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → Session.FormatsRoundTrip.of Session.wire Session.impl (Checkpoint.Store.forgetsDescription Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_stored_parts

private theorem formats_round_trip_rejects_current_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.encode Handoff.decode
            (Checkpoint.Store.versionBlind Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  intro h
  -- a reader that takes a format 4 record for today's keeps its `started_by` label as a starter
  have k :=
    (h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.1 ⟨Vt.Vt.init 1 1, "", [("started_by", "x")]⟩
      (.init 1 1) ⟨(Checkpoint.saveV4 ⟨Vt.Vt.init 1 1, "", [("started_by", "x")]⟩).toArray⟩
      (by simp [Checkpoint.saveV4_bytes, Checkpoint.Store.versionBlind])
  simp only [Checkpoint.Store.versionBlind, store_load] at k
  rw [Checkpoint.saveV4_retag, Checkpoint.loadBytes_saveBytes_live _ (.init 1 1)] at k
  simp at k

theorem formats_round_trip_rejects_current :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → Session.FormatsRoundTrip.of Session.wire Session.impl (Checkpoint.Store.versionBlind Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_current_parts

private theorem resume_restores_parts :
    App.ResumeRestores App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
      Vt.Vt.Decodable State.boot Session.bootVt State.terminal State.fieldList Import.impl := by
  rw [App.ResumeRestores, App.client_recover, App.client_shows]
  refine
    ⟨fun c live metaKv => ?_, App.Recovery.recovery_exact, Import.Resurrect.checkpoint_metadata,
      App.Capture.shows_exact⟩
  have loaded :
    Checkpoint.loadBytes (Checkpoint.saveBytes c) = some { c with vt := c.vt.quiesce } :=
    Checkpoint.loadBytes_saveBytes_live c live
  obtain ⟨_, restored, terminal, -, labels, -⟩ := Session.boot_observed c.vt.quiesce c.fields metaKv
  simp only [store_load, store_save, loaded, Option.map_some, Option.getD_some, restored]
  exact ⟨terminal, labels⟩

theorem resume_restores :
    App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.impl Import.impl :=
  resume_restores_parts

private theorem resume_restores_rejects_fresh_parts :
    ¬App.ResumeRestores App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable State.boot (fun (_ : Option Vt.Vt) => Vt.Vt.init 1 1) State.terminal
        State.fieldList Import.impl := by
  intro h
  -- a resume that boots a fresh screen whatever loads
  have fresh := (h.1 ⟨Vt.Vt.init 2 1, "", []⟩ (.init 2 1) []).1
  obtain ⟨-, -, terminal, -, -, -⟩ :=
    Session.boot_observed (Vt.Vt.init 1 1)
      (((Checkpoint.loadBytes (Checkpoint.saveBytes ⟨Vt.Vt.init 2 1, "", []⟩)).map (·.fields)).getD
        [])
      []
  simp only [store_load, store_save] at fresh
  rw [terminal] at fresh
  exact absurd (congrArg Vt.Vt.colCount fresh) (by decide +kernel)

theorem resume_restores_rejects_fresh :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable (Session.Machine.bootsBlank (Vt.Vt.init 1 1) Session.impl) Import.impl :=
  resume_restores_rejects_fresh_parts

private theorem resume_restores_rejects_missing_parts :
    ¬App.ResumeRestores (App.Client.damagedAsMissing App.client Session.store) Session.store
        Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable State.boot Session.bootVt
        State.terminal State.fieldList Import.impl := by
  intro h
  -- a command that takes bytes that do not load for no checkpoint
  have empty : Checkpoint.loadBytes ByteArray.empty = none := rfl
  have taken := h.2.1 true (some ByteArray.empty)
  simp [App.Client.damagedAsMissing, empty] at taken

theorem resume_restores_rejects_missing :
    ¬App.ResumeRestores.of (App.Client.damagedAsMissing App.client Session.store) Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.impl Import.impl :=
  resume_restores_rejects_missing_parts

private theorem resume_restores_rejects_blank_parts :
    ¬App.ResumeRestores App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable State.boot Session.bootVt State.terminal State.fieldList
        (Import.Importer.blank Import.impl (Vt.Vt.init 1 1)) := by
  intro h
  -- an import that adopts every pane as a blank checkpoint, in no directory
  exact absurd (h.2.2.1 { name := "a", dir := "x", line := 0 } none).1 (by decide)

theorem resume_restores_rejects_blank :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.impl (Import.Importer.blank Import.impl (Vt.Vt.init 1 1)) :=
  resume_restores_rejects_blank_parts

private theorem resume_restores_rejects_final_first_parts :
    ¬App.ResumeRestores (App.Client.finalFirst App.client) Session.store Vt.Vt.init Vt.Vt.feed
        Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable State.boot Session.bootVt State.terminal
        State.fieldList Import.impl := by
  intro h
  -- a capture that shows the final screen before the checkpoint, passing over a damaged one
  have empty : Checkpoint.loadBytes ByteArray.empty = none := rfl
  have loaded := Checkpoint.loadBytes_saveBytes_live ⟨Vt.Vt.init 1 1, "", []⟩ (.init 1 1)
  have shown :=
    h.2.2.2 (some ByteArray.empty) (some (Checkpoint.saveBytes ⟨Vt.Vt.init 1 1, "", []⟩))
  simp [App.Client.finalFirst, App.client_shows, App.Capture.shows_exact, empty, loaded] at shown

theorem resume_restores_rejects_final_first :
    ¬App.ResumeRestores.of (App.Client.finalFirst App.client) Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.impl Import.impl :=
  resume_restores_rejects_final_first_parts

private theorem resume_restores_rejects_checkpoint_only_parts :
    ¬App.ResumeRestores (App.Client.checkpointOnly App.client) Session.store Vt.Vt.init Vt.Vt.feed
        Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable State.boot Session.bootVt State.terminal
        State.fieldList Import.impl := by
  intro h
  -- a capture that never shows the final screen a program left
  have loaded := Checkpoint.loadBytes_saveBytes_live ⟨Vt.Vt.init 1 1, "", []⟩ (.init 1 1)
  have shown := h.2.2.2 none (some (Checkpoint.saveBytes ⟨Vt.Vt.init 1 1, "", []⟩))
  simp [App.Client.checkpointOnly, App.client_shows, App.Capture.shows_exact, loaded] at shown

theorem resume_restores_rejects_checkpoint_only :
    ¬App.ResumeRestores.of (App.Client.checkpointOnly App.client) Session.store Vt.Vt.init
        Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.impl Import.impl :=
  resume_restores_rejects_checkpoint_only_parts

end Linger
