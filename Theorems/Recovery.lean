module

public import Linger.App.CoreCode.Capture
public import Linger.App.CoreCode.Handover
public import Linger.App.CoreCode.Recovery
public import Linger.Import.CoreCode.Resurrect
public import Linger.Session.CoreCode
public import Linger.Session.CoreCode.Checkpoint
public import Linger.Session.CoreCode.Handoff
public import Os.WorldSpec
public import Linger.Session.WorldSpec
public import Linger.Session.CoreSpec
public import Terminal.CoreCode.Replay
public import Terminal.CoreSpec
import all Linger.App.Proofs.Api
import all Linger.App.Proofs.Capture
import all Linger.App.Proofs.Commands
import all Linger.App.Proofs.Entry
import all Linger.App.Proofs.Kill
import all Linger.App.Proofs.Recovery
import Linger.App.Proofs.Handover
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

theorem handoff_carries (s : State) (w : Handoff.World)
    (h :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        (Checkpoint.Decoded Checkpoint.loadBytes) s.terminal)
    (quiet : s.terminal.quiesce = s.terminal) : Handoff.decode (Handoff.encode s w) = some (s, w) :=
  Handoff.decode_encode s w (Checkpoint.live_of_decoded h) quiet

/-- A world a daemon could hand over, for the kills. -/
private def someWorld : Handoff.World :=
  { listenFd := 0, ptyFd := 0, childPid := 0, signals := (0, 0), locks := [], conns := [],
    ptyIn := [], login := false, asker := 0 }

private theorem init_quiet : (Vt.Vt.init 1 1).quiesce = Vt.Vt.init 1 1 := Vt.quiesce_of_quiet rfl

theorem handoff_carries_rejects_rebuilt :
    ¬∀ (s : State) (w : Handoff.World),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
            (Checkpoint.Decoded Checkpoint.loadBytes) s.terminal →
          s.terminal.quiesce = s.terminal →
          Handoff.decode
              ((fun (s : State) (w : Handoff.World) =>
                  Handoff.encode (State.boot s.terminal s.fieldList []) w)
                s w) =
            some (s, w) := by
  intro h
  have carried := h (State.boot (Vt.Vt.init 1 1) [] [("k", "v")]) someWorld (.init 1 1) init_quiet
  rw [Handoff.decode_encode _ _ (.init 1 1) init_quiet] at carried
  simp [State.boot, State.terminal, State.fieldList] at carried

theorem upgrade_keeps (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat)
    (keeps : Os.Exec.Keeps exec) (pid : Nat) (w : Handoff.World) :
    (exec pid [w.childPid] (Handoff.kept w)).1 = pid ∧
      (exec pid [w.childPid] (Handoff.kept w)).2.1 = [w.childPid] ∧
      ∀ fd ∈ w.fds, fd ∈ (exec pid [w.childPid] (Handoff.kept w)).2.2 := by
  rw [keeps pid [w.childPid] (Handoff.kept w)]
  exact ⟨rfl, rfl, Handoff.fds_kept w⟩

theorem upgrade_keeps_rejects_unconnected :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          ∀ (pid : Nat) (w : Handoff.World),
            (exec pid [w.childPid] ((fun (w : Handoff.World) => [w.listenFd, w.ptyFd]) w)).1 = pid ∧
              (exec pid [w.childPid] ((fun (w : Handoff.World) => [w.listenFd, w.ptyFd]) w)).2.1 =
                [w.childPid] ∧
              ∀ fd ∈ w.fds,
                fd ∈
                  (exec pid [w.childPid]
                      ((fun (w : Handoff.World) => [w.listenFd, w.ptyFd]) w)).2.2 := by
  intro h
  -- an exec that keeps the socket and the pty, and closes a lock
  have kept :=
    (h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl) 0
          { listenFd := 3, ptyFd := 4, childPid := 1, signals := (5, 6), locks := [7], conns := [],
            ptyIn := [], login := false, asker := 0 }).2.2
      7 (by simp [Handoff.World.fds])
  simp at kept

theorem upgrade_probes (bytes : List UInt8) (reported : Option (List Nat)) (taken : Option Bool) :
    Upgrade.takes bytes = (Handoff.load bytes).isSome ∧
      (Upgrade.proceeds reported taken = true ↔
        (∃ formats, reported = some formats ∧ Handoff.version ∈ formats) ∧ taken = some true) :=
  ⟨Upgrade.takes_eq bytes, Upgrade.proceeds_iff reported taken⟩

theorem upgrade_probes_rejects_unprobed :
    ¬∀ (bytes : List UInt8) (reported : Option (List Nat)) (taken : Option Bool),
        Upgrade.takes bytes = (Handoff.load bytes).isSome ∧
          ((fun (_ : Option (List Nat)) (_ : Option Bool) => true) reported taken = true ↔
            (∃ formats, reported = some formats ∧ Handoff.version ∈ formats) ∧
              taken = some true) := by
  intro h
  obtain ⟨⟨_, none_some, _⟩, _⟩ := (h [] none none).2.1 rfl
  cases none_some

theorem upgrade_probes_rejects_unasked :
    ¬∀ (bytes : List UInt8) (reported : Option (List Nat)) (taken : Option Bool),
        Upgrade.takes bytes = (Handoff.load bytes).isSome ∧
          (Upgrade.skipsTake Upgrade.proceeds reported taken = true ↔
            (∃ formats, reported = some formats ∧ Handoff.version ∈ formats) ∧
              taken = some true) := by
  intro h
  have formatsAlone : Upgrade.skipsTake Upgrade.proceeds (some [Handoff.version]) none = true :=
    (Upgrade.proceeds_iff (some [Handoff.version]) (some true)).2 ⟨⟨_, rfl, by simp⟩, rfl⟩
  obtain ⟨_, none_true⟩ := (h [] (some [Handoff.version]) none).2.1 formatsAlone
  cases none_true

theorem upgrade_probes_rejects_credulous :
    ¬∀ (bytes : List UInt8) (reported : Option (List Nat)) (taken : Option Bool),
        Upgrade.takesAll bytes = (Handoff.load bytes).isSome ∧
          (Upgrade.proceeds reported taken = true ↔
            (∃ formats, reported = some formats ∧ Handoff.version ∈ formats) ∧
              taken = some true) := by
  intro h
  have empty := (h [] none none).1
  simp [Upgrade.takesAll, Handoff.load_nil] at empty

theorem attach_upgrades (mode : Mode) (b : Nat) (info : List (String × String)) (took : Bool) :
    (App.Handover.plan mode b info = .handOver ↔
        mode = .writable ∧
          (App.Handover.Daemon.ofInfo info).hands = true ∧
          (App.Handover.Daemon.ofInfo info).older b = true) ∧
      (mode = .writable →
        (App.Handover.Daemon.ofInfo info).hands = true →
        (∃ n,
            App.Handover.after (App.Handover.plan mode b info) took
                  (App.Handover.Daemon.ofInfo info) b =
                some n ∧
              b ≤ n) ∨
          App.Handover.plan mode b info = .handOver ∧
            took = false ∧
            App.Handover.after (App.Handover.plan mode b info) took
                (App.Handover.Daemon.ofInfo info) b =
              (App.Handover.Daemon.ofInfo info).build) :=
  ⟨App.Handover.plan_eq_handOver mode b info, App.Handover.after_plan mode b info took⟩

/-- What a daemon of this version answers of its handoff and its build, when it reports build `n`:
the format it writes, which this version reads. -/
private theorem reported (n : Nat) :
    App.Handover.Daemon.ofInfo [("handoff", Nat.repr Handoff.version), ("build", Nat.repr n)] =
      { handoff := some Handoff.version, build := some n } := by
  have other : ("build" == "handoff") = false := by decide
  simp [App.Handover.Daemon.ofInfo, List.lookup, other, Nat.toNat?_repr]

theorem attach_upgrades_rejects_kept :
    ¬∀ (mode : Mode) (b : Nat) (info : List (String × String)) (took : Bool),
        ((fun (_ : Mode) (_ : Nat) (_ : List (String × String)) => App.Handover.Plan.keep) mode b
                info =
              .handOver ↔
            mode = .writable ∧
              (App.Handover.Daemon.ofInfo info).hands = true ∧
              (App.Handover.Daemon.ofInfo info).older b = true) ∧
          (mode = .writable →
            (App.Handover.Daemon.ofInfo info).hands = true →
            (∃ n,
                App.Handover.after
                      ((fun (_ : Mode) (_ : Nat) (_ : List (String × String)) =>
                          App.Handover.Plan.keep)
                        mode b info)
                      took (App.Handover.Daemon.ofInfo info) b =
                    some n ∧
                  b ≤ n) ∨
              (fun (_ : Mode) (_ : Nat) (_ : List (String × String)) => App.Handover.Plan.keep) mode
                    b info =
                  .handOver ∧
                took = false ∧
                App.Handover.after
                    ((fun (_ : Mode) (_ : Nat) (_ : List (String × String)) =>
                        App.Handover.Plan.keep)
                      mode b info)
                    took (App.Handover.Daemon.ofInfo info) b =
                  (App.Handover.Daemon.ofInfo info).build) := by
  intro h
  -- a daemon of build 0 that hands its session over to this version is left running
  have kept :=
    ((h .writable 1 [("handoff", Nat.repr Handoff.version), ("build", Nat.repr 0)] true).1).mpr
      ⟨rfl, by
        rw [reported]; decide, by
        rw [reported]; decide⟩
  exact absurd kept (by decide)

theorem attach_upgrades_rejects_equal :
    ¬∀ (mode : Mode) (b : Nat) (info : List (String × String)) (took : Bool),
        (App.Handover.anyBuild mode b info = .handOver ↔
            mode = .writable ∧
              (App.Handover.Daemon.ofInfo info).hands = true ∧
              (App.Handover.Daemon.ofInfo info).older b = true) ∧
          (mode = .writable →
            (App.Handover.Daemon.ofInfo info).hands = true →
            (∃ n,
                App.Handover.after (App.Handover.anyBuild mode b info) took
                      (App.Handover.Daemon.ofInfo info) b =
                    some n ∧
                  b ≤ n) ∨
              App.Handover.anyBuild mode b info = .handOver ∧
                took = false ∧
                App.Handover.after (App.Handover.anyBuild mode b info) took
                    (App.Handover.Daemon.ofInfo info) b =
                  (App.Handover.Daemon.ofInfo info).build) := by
  intro h
  -- a daemon of the attaching binary's own build would be handed over to it
  have equal :=
    ((h .writable 1 [("handoff", Nat.repr Handoff.version), ("build", Nat.repr 1)] true).1).mp
      (by
        simp only [App.Handover.anyBuild, reported]; decide)
  have older := equal.2.2
  rw [reported] at older
  exact absurd older (by decide)

theorem attach_upgrades_rejects_watcher :
    ¬∀ (mode : Mode) (b : Nat) (info : List (String × String)) (took : Bool),
        (App.Handover.anyMode mode b info = .handOver ↔
            mode = .writable ∧
              (App.Handover.Daemon.ofInfo info).hands = true ∧
              (App.Handover.Daemon.ofInfo info).older b = true) ∧
          (mode = .writable →
            (App.Handover.Daemon.ofInfo info).hands = true →
            (∃ n,
                App.Handover.after (App.Handover.anyMode mode b info) took
                      (App.Handover.Daemon.ofInfo info) b =
                    some n ∧
                  b ≤ n) ∨
              App.Handover.anyMode mode b info = .handOver ∧
                took = false ∧
                App.Handover.after (App.Handover.anyMode mode b info) took
                    (App.Handover.Daemon.ofInfo info) b =
                  (App.Handover.Daemon.ofInfo info).build) := by
  intro h
  -- a read-only attach would hand an older daemon over
  have watched :=
    ((h .readOnly 1 [("handoff", Nat.repr Handoff.version), ("build", Nat.repr 0)] true).1).mp
      (by
        simp only [App.Handover.anyMode, reported]; decide)
  exact absurd watched.1 (by decide)

theorem formats_round_trip (afterSave : List UInt8 → Option (List UInt8))
    (kept : Record.Kept afterSave) :
    Session.FormatsRoundTrip Wire.encode Wire.Decoder.feed Wire.inputFrames Wire.admits Wire.named
      State.boot Handoff.load Session.step Session.infoFields Handoff.encode Handoff.decode
      Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
      Vt.Vt.Decodable Record.encode Record.answer afterSave :=
  ⟨fun ms fits chunks cut => by
    rw [Wire.feedAll_feed]
    exact Wire.decode_encode_chunked ms (fun m hm => Wire.fits_wf m (fits m hm)) chunks cut,
    Wire.inputFrames_exact, Wire.admits_iff, Wire.named_reads, fun _ _ s _ =>
    ⟨(Session.infoFields_wire s).1, Handoff.encode_header s⟩, Handoff.decode_unknown,
    Checkpoint.loadBytes_saveBytes_live, fun _ _ loaded =>
    ⟨Checkpoint.loadBytes_decodable loaded, Checkpoint.loadBytes_resave loaded⟩,
    fun c live undescribed old format3 => by
    rw [Checkpoint.loadBytes_format3 c live old format3,
      Checkpoint.readFields_three c.fields undescribed],
    fun c live old format4 => by
    rw [Checkpoint.loadBytes_format4 c live old format4, Checkpoint.readFields_four],
    Record.reads_back kept⟩

theorem formats_round_trip_rejects_silence :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip (fun (_ : Wire.Msg) => ([] : List UInt8)) Wire.Decoder.feed
            Wire.inputFrames Wire.admits Wire.named State.boot Handoff.load Session.step
            Session.infoFields Handoff.encode Handoff.decode Checkpoint.saveBytes
            Checkpoint.loadBytes Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Record.encode Record.answer afterSave := by
  intro h
  -- a file system that keeps every record whole, as the claim says, and a message sent as nothing
  have read := (h some (fun _ => rfl)).1 [.done] (by simp [Wire.Msg.Fits]) [] (by simp)
  exact absurd (congrArg Prod.snd read) (by simp [Wire.feedAll])

theorem formats_round_trip_rejects_one :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Wire.encode Wire.Decoder.feed
            (fun (bytes : List UInt8) => [Wire.Msg.input bytes]) Wire.admits Wire.named State.boot
            Handoff.load Session.step Session.infoFields Handoff.encode Handoff.decode
            Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable Record.encode Record.answer afterSave := by
  intro h
  -- typed bytes one frame over the cap, sent as one frame
  obtain ⟨_, _, _, fits⟩ := (h some (fun _ => rfl)).2.1 (List.replicate (Wire.maxPayload + 1) 0)
  have whole := fits _ (List.mem_singleton_self _)
  simp only [Wire.Msg.Fits, List.length_replicate] at whole
  omega

theorem formats_round_trip_rejects_any :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Wire.encode Wire.Decoder.feed Wire.inputFrames
            (fun (_ : Option Nat) => true) Wire.named State.boot Handoff.load Session.step
            Session.infoFields Handoff.encode Handoff.decode Checkpoint.saveBytes
            Checkpoint.loadBytes Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Record.encode Record.answer afterSave := by
  intro h
  -- an attach that names no protocol level
  cases ((h some (fun _ => rfl)).2.2.1 none).1 rfl

theorem formats_round_trip_rejects_unread :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Wire.encode Wire.Decoder.feed Wire.inputFrames Wire.admits
            (fun (fields : List (String × String)) => fields) State.boot Handoff.load Session.step
            Session.infoFields Handoff.encode Handoff.decode Checkpoint.saveBytes
            Checkpoint.loadBytes Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Record.encode Record.answer afterSave := by
  intro h
  -- a reader that leaves an older daemon's field as it was still reads `protocol`
  have k := ((h some (fun _ => rfl)).2.2.2.1 [("protocol", "4")]).1
  simp at k

theorem formats_round_trip_rejects_dropped :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Wire.encode Wire.Decoder.feed Wire.inputFrames Wire.admits
            (fun (fields : List (String × String)) => fields.filter (·.1 != "protocol")) State.boot
            Handoff.load Session.step Session.infoFields Handoff.encode Handoff.decode
            Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable Record.encode Record.answer afterSave := by
  intro h
  -- a reader that drops an older daemon's `protocol` reads no `wire` from it
  have k := ((h some (fun _ => rfl)).2.2.2.1 [("protocol", "4")]).2.1
  simp at k

theorem formats_round_trip_rejects_empty :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Wire.encode Wire.Decoder.feed Wire.inputFrames Wire.admits
            Wire.named State.boot Handoff.load Session.step
            (fun (_ : State) => ([] : List (String × String))) Handoff.encode Handoff.decode
            Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable Record.encode Record.answer afterSave := by
  intro h
  -- a daemon just booted, whose `info` answer lists nothing
  exact
    absurd
      ((h some (fun _ => rfl)).2.2.2.2.1 (.boot (Vt.Vt.init 1 1) [] []) []
          (State.boot (Vt.Vt.init 1 1) [] []) rfl).1
      (by simp)

theorem formats_round_trip_rejects_unversioned :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Wire.encode Wire.Decoder.feed Wire.inputFrames Wire.admits
            Wire.named State.boot Handoff.load Session.step Session.infoFields Handoff.encode
            (fun (bytes : List UInt8) =>
              Handoff.decode
                (Handoff.header Handoff.version ++
                  bytes.drop (Handoff.header Handoff.version).length))
            Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable Record.encode Record.answer afterSave := by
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

theorem formats_round_trip_rejects_refusal :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Wire.encode Wire.Decoder.feed Wire.inputFrames Wire.admits
            Wire.named State.boot Handoff.load Session.step Session.infoFields Handoff.encode
            Handoff.decode Checkpoint.saveBytes
            (fun (_ : ByteArray) => (none : Option (Checkpoint.Ckpt Vt.Vt))) Vt.Vt.init Vt.Vt.feed
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Record.encode Record.answer afterSave := by
  intro h
  -- a reader that refuses every checkpoint, a fresh screen's among them
  cases (h some (fun _ => rfl)).2.2.2.2.2.2.1 ⟨Vt.Vt.init 1 1, "", []⟩ (.init 1 1)

theorem formats_round_trip_rejects_fixed :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Wire.encode Wire.Decoder.feed Wire.inputFrames Wire.admits
            Wire.named State.boot Handoff.load Session.step Session.infoFields Handoff.encode
            Handoff.decode
            (fun (_ : Checkpoint.Ckpt Vt.Vt) => Checkpoint.saveBytes ⟨Vt.Vt.init 1 1, "x", []⟩)
            Checkpoint.loadBytes Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Record.encode Record.answer afterSave := by
  intro h
  -- a writer that saves one checkpoint whatever it is given, so another saved one reads as it
  have empty := Checkpoint.loadBytes_saveBytes_live ⟨Vt.Vt.init 1 1, "", []⟩ (.init 1 1)
  have other := Checkpoint.loadBytes_saveBytes_live ⟨Vt.Vt.init 1 1, "x", []⟩ (.init 1 1)
  have same := ((h some (fun _ => rfl)).2.2.2.2.2.2.2.1 _ _ empty).2.symm.trans other
  exact absurd (congrArg (Option.map Checkpoint.Ckpt.cwd) same) (by decide)

theorem formats_round_trip_rejects_stored :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Wire.encode Wire.Decoder.feed Wire.inputFrames Wire.admits
            Wire.named State.boot Handoff.load Session.step Session.infoFields Handoff.encode
            Handoff.decode Checkpoint.saveBytes
            (fun (b : ByteArray) =>
              (Checkpoint.loadBytes b).map fun (c : Checkpoint.Ckpt Vt.Vt) =>
                (⟨c.vt, c.cwd, c.fields.filter (·.1 != "description")⟩ : Checkpoint.Ckpt Vt.Vt))
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Record.encode
            Record.answer afterSave := by
  intro h
  -- a reader that drops the description an older record reads with
  have k :=
    (h some (fun _ => rfl)).2.2.2.2.2.2.2.2.1 ⟨Vt.Vt.init 1 1, "", [("tmux.window-title", "w")]⟩
      (.init 1 1) (by simp)
      ⟨([0x4C, 0x4E, 0x47, 0x52, 3] ++
            (Checkpoint.saveBytes
                  ⟨Vt.Vt.init 1 1, "", [("tmux.window-title", "w")]⟩).data.toList.drop
              5).toArray⟩
      (by simp)
  simp only [] at k
  rw [(formats_round_trip some (fun _ => rfl)).2.2.2.2.2.2.2.2.1
      ⟨Vt.Vt.init 1 1, "", [("tmux.window-title", "w")]⟩ (.init 1 1) (by simp) _ (by simp)] at k
  simp [Checkpoint.importDescription] at k

theorem formats_round_trip_rejects_current :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Wire.encode Wire.Decoder.feed Wire.inputFrames Wire.admits
            Wire.named State.boot Handoff.load Session.step Session.infoFields Handoff.encode
            Handoff.decode Checkpoint.saveBytes
            (fun (b : ByteArray) => Checkpoint.loadBytes (b.set! 4 5)) Vt.Vt.init Vt.Vt.feed
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Record.encode Record.answer afterSave := by
  intro h
  -- a reader that takes a format 4 record for today's keeps its `started_by` label as a starter
  have k :=
    (h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.1 ⟨Vt.Vt.init 1 1, "", [("started_by", "x")]⟩
      (.init 1 1) ⟨(Checkpoint.saveV4 ⟨Vt.Vt.init 1 1, "", [("started_by", "x")]⟩).toArray⟩
      (by simp [Checkpoint.saveV4_bytes])
  simp only [] at k
  rw [Checkpoint.saveV4_retag, Checkpoint.loadBytes_saveBytes_live _ (.init 1 1)] at k
  simp at k

theorem resume_restores :
    App.ResumeRestores App.Recovery.decide Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init
      Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable State.boot Session.bootVt State.terminal
      State.fieldList Import.Resurrect.checkpoint App.Capture.shows := by
  refine
    ⟨fun c live metaKv => ?_, App.Recovery.recovery_exact, Import.Resurrect.checkpoint_metadata,
      App.Capture.shows_exact⟩
  have loaded :
    Checkpoint.loadBytes (Checkpoint.saveBytes c) = some { c with vt := c.vt.quiesce } :=
    Checkpoint.loadBytes_saveBytes_live c live
  obtain ⟨_, restored, terminal, -, labels, -⟩ := Session.boot_observed c.vt.quiesce c.fields metaKv
  simp only [loaded, Option.map_some, Option.getD_some, restored]
  exact ⟨terminal, labels⟩

theorem resume_restores_rejects_fresh :
    ¬App.ResumeRestores App.Recovery.decide Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init
        Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable State.boot
        (fun (_ : Option Vt.Vt) => Vt.Vt.init 1 1) State.terminal State.fieldList
        Import.Resurrect.checkpoint App.Capture.shows := by
  intro h
  -- a resume that boots a fresh screen whatever loads
  have fresh := (h.1 ⟨Vt.Vt.init 2 1, "", []⟩ (.init 2 1) []).1
  obtain ⟨-, -, terminal, -, -, -⟩ :=
    Session.boot_observed (Vt.Vt.init 1 1)
      (((Checkpoint.loadBytes (Checkpoint.saveBytes ⟨Vt.Vt.init 2 1, "", []⟩)).map (·.fields)).getD
        [])
      []
  rw [terminal] at fresh
  exact absurd (congrArg Vt.Vt.colCount fresh) (by decide +kernel)

theorem resume_restores_rejects_missing :
    ¬App.ResumeRestores
        (fun (create : Bool) (file : Option ByteArray) =>
          ((file.bind Checkpoint.loadBytes).map App.Recovery.resume).getD
            (if create then App.Recovery.fresh else .refuse .notFound))
        Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable State.boot Session.bootVt State.terminal State.fieldList
        Import.Resurrect.checkpoint App.Capture.shows := by
  intro h
  -- a command that takes bytes that do not load for no checkpoint
  have empty : Checkpoint.loadBytes ByteArray.empty = none := rfl
  have taken := h.2.1 true (some ByteArray.empty)
  simp [empty] at taken

theorem resume_restores_rejects_blank :
    ¬App.ResumeRestores App.Recovery.decide Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init
        Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable State.boot Session.bootVt
        State.terminal State.fieldList
        (fun (_ : Import.Resurrect.Pane) (_ : Option String) =>
          (⟨Vt.Vt.init 1 1, "", []⟩ : Checkpoint.Ckpt Vt.Vt))
        App.Capture.shows := by
  intro h
  -- an import that adopts every pane as a blank checkpoint, in no directory
  exact absurd (h.2.2.1 { name := "a", dir := "x", line := 0 } none).1 (by decide)

theorem resume_restores_rejects_final_first :
    ¬App.ResumeRestores App.Recovery.decide Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init
        Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable State.boot Session.bootVt
        State.terminal State.fieldList Import.Resurrect.checkpoint
        (fun (saved final : Option ByteArray) => App.Capture.shows (final.or saved) none) := by
  intro h
  -- a capture that shows the final screen before the checkpoint, passing over a damaged one
  have empty : Checkpoint.loadBytes ByteArray.empty = none := rfl
  have loaded := Checkpoint.loadBytes_saveBytes_live ⟨Vt.Vt.init 1 1, "", []⟩ (.init 1 1)
  have shown :=
    h.2.2.2 (some ByteArray.empty) (some (Checkpoint.saveBytes ⟨Vt.Vt.init 1 1, "", []⟩))
  simp [App.Capture.shows_exact, empty, loaded] at shown

theorem resume_restores_rejects_checkpoint_only :
    ¬App.ResumeRestores App.Recovery.decide Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init
        Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable State.boot Session.bootVt
        State.terminal State.fieldList Import.Resurrect.checkpoint
        (fun (saved _ : Option ByteArray) => App.Capture.shows saved none) := by
  intro h
  -- a capture that never shows the final screen a program left
  have loaded := Checkpoint.loadBytes_saveBytes_live ⟨Vt.Vt.init 1 1, "", []⟩ (.init 1 1)
  have shown := h.2.2.2 none (some (Checkpoint.saveBytes ⟨Vt.Vt.init 1 1, "", []⟩))
  simp [App.Capture.shows_exact, loaded] at shown

end Linger
