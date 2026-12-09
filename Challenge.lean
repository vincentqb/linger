module

public import Linger.App.CoreSpec
public import Linger.Display.CoreSpec
public import Linger.Import.CoreSpec
public import Linger.Os.CoreSpec
public import Linger.Selector.CoreSpec
public import Linger.Session.CoreSpec
public import Linger.Target.CoreSpec
public import Linger.Session.WorldSpec
public import Linger.Target.WorldSpec
public import Terminal.CoreCode.Mediation
public import Terminal.CoreCode.Render
public import Terminal.CoreCode.Replay
public import Terminal.CoreSpec
public import Terminal.CoreCode.Title
public import Terminal.CoreCode.Vt
public import Os.WorldSpec
public import ExactJSON.Codec
public import ExactJSON.Canonical
meta import SoftwareChallenge

public section

open Linger.App Linger.Display Linger.Session Linger.Target Terminal

def Linger.App.Entry.route : List String → App.Entry.Route := sorry

def Linger.App.Commands.table : List App.Commands.Command := sorry

def Linger.App.Commands.lookup : String → Option App.Commands.Command := sorry

def Linger.App.Commands.helpLine : App.Commands.Command → String := sorry

def Linger.App.Commands.helpLines : List String := sorry

def Linger.App.Commands.versionLine : String := sorry

def Linger.App.Api.parse : List String → Option App.Api.Request := sorry

def Linger.App.Api.plan : App.Api.Request → App.Api.Act := sorry

def Linger.App.Api.answer : App.Api.Found → Os.Answer := sorry

def Linger.App.Api.Said.render : App.Api.Said → String := sorry

def Linger.App.Fields.table : List App.Fields.Field := sorry

def Linger.Os.Answer.code : Os.Answer → UInt32 := sorry

def Linger.App.Wait.heldNameMs : Nat := sorry

def Linger.App.Wait.decide : Option Nat → Option Nat → Nat → App.Wait.Heard → App.Wait.Next := sorry

def Linger.App.Kill.decide : Nat → Nat → App.Kill.Heard → App.Kill.Next := sorry

def Linger.App.Recovery.decide : Bool → Option ByteArray → App.Recovery (Checkpoint.Ckpt Vt.Vt) :=
  sorry

def Linger.App.Recovery.visit : Bool → Option (List UInt8) → List App.Visit.Step := sorry

def Linger.App.Capture.plan : List App.Capture.Step := sorry

def Linger.App.Capture.phases : List App.Capture.Step → List App.Capture.Phase := sorry

def Linger.App.Capture.shows : Option ByteArray → Option ByteArray → App.Capture.Shown Vt.Vt :=
  sorry

def Linger.App.Handover.plan : Session.Mode → Nat → List (String × String) → App.Handover.Plan :=
  sorry

@[instance_reducible]
def Linger.App.Serve.Method.reader : ExactJSON.FromValue Serve.Method := sorry

def Linger.App.Serve.readLine : ByteArray → Except ExactJSON.ReadError ExactJSON.Value := sorry

def Linger.App.Serve.Call.request? : Serve.Call → Except String (App.Api.Request × List UInt8) :=
  sorry

def Linger.App.Serve.result : App.Api.Found → Serve.Shows → ExactJSON.Value := sorry

def Linger.App.Serve.records : List (List (String × String)) → List Serve.Record := sorry

def Linger.App.Serve.State : Type := sorry

def Linger.App.Serve.State.init : App.Serve.State := sorry

def Linger.App.Serve.State.phase : App.Serve.State → Serve.Phase := sorry

def Linger.App.Serve.step :
    App.Serve.State → Serve.Event → App.Serve.State × List Serve.Effect := sorry

def Linger.App.Serve.State.subscription : App.Serve.State → Option Serve.Id := sorry

def Linger.App.Serve.State.told : App.Serve.State → Option (List Serve.Record) := sorry

def Linger.App.Serve.State.latest : App.Serve.State → Option (List Serve.Record) := sorry

def Linger.App.Serve.Log.push {α : Type} : Nat → Serve.Log α → α → Serve.Log α := sorry

def Linger.App.Serve.State.watching : App.Serve.State → Serve.Id → Option Serve.Watch := sorry

def Linger.App.Serve.State.client : App.Serve.State → String := sorry

def Linger.App.Serve.Line.of : Vt.Row → Serve.Line := sorry

def Linger.App.Serve.Screen.render : Vt.Vt → Serve.Screen := sorry

def Linger.App.Serve.Screen.changes : Serve.Screen → Serve.Screen → Serve.Screen.Update := sorry

def Linger.App.Serve.paint : List UInt8 → List UInt8 := sorry

def Linger.App.Serve.Table.row : Vt.Row → List Serve.Table.Span := sorry

def Linger.App.Serve.Table.render : Vt.Vt → Serve.Table.Grid := sorry

def Linger.App.Serve.Table.changes :
    Nat → Option Serve.Table.Grid → Serve.Table.Grid → Serve.Table.Frame := sorry

def Linger.App.Serve.Table.Peer.State : Type := sorry

def Linger.App.Serve.Table.Peer.start :
    String → Bool → App.Serve.Table.Peer.State × List Serve.Table.Peer.Effect := sorry

def Linger.App.Serve.Table.Peer.State.readOnly : App.Serve.Table.Peer.State → Bool := sorry

def Linger.App.Serve.Table.Peer.State.version : App.Serve.Table.Peer.State → Nat := sorry

def Linger.App.Serve.Table.Peer.State.ended : App.Serve.Table.Peer.State → Bool := sorry

@[instance_reducible]
def Linger.App.Serve.Table.Peer.Control.reader : ExactJSON.FromValue Serve.Table.Peer.Control :=
  sorry

def Linger.App.Serve.Table.Peer.step :
    App.Serve.Table.Peer.State →
      Serve.Table.Peer.Event → App.Serve.Table.Peer.State × List Serve.Table.Peer.Effect := sorry

def Linger.App.Serve.Remote.heard : List ExactJSON.Value → UInt32 → Serve.Remote.Heard := sorry

def Linger.App.Serve.Remote.rows : String → List Serve.Record → List Serve.Record := sorry

def Linger.App.Serve.Remote.call :
    App.Api.Request → String → List UInt8 → Option (String × ExactJSON.Value) := sorry

def Linger.App.Serve.Remote.relay : Serve.Id → ExactJSON.Value → List Wire.Msg := sorry

def Linger.App.Serve.Remote.keys : Serve.Id → List UInt8 → ExactJSON.Value := sorry

def Linger.App.Serve.Remote.found : Os.Answer → Serve.Shows → App.Api.Found := sorry

def Linger.App.Serve.Remote.said : String → Serve.Shows → List String := sorry

def Linger.Target.Name.check : String → Option String := sorry

def Linger.Target.Name.accept : String → Option String := sorry

def Linger.Target.Remote.targetArgs : List String → Option (String × List String) := sorry

def Linger.Target.Remote.argv : Remote.Transport → List String := sorry

def Linger.Target.Remote.scrub : String → String := sorry

def Linger.Target.Remote.checkHosts : List String → Except String (List String) := sorry

def Linger.Target.Remote.targetValid : String → Bool := sorry

def Linger.Os.Env.shellOf : Option String → String := sorry

def Linger.Os.Env.remotesFile : Option String → Option String := sorry

def Linger.Os.Env.detachEnabled : Bool → Option String → Bool := sorry

def Linger.Os.Env.resumeDir : Option String → String → Bool → Option String := sorry

def Linger.Os.Env.withColor : Bool → Option String → Option String → Bool := sorry

def Linger.Display.Status.classify : Status.Obs → Status.Status := sorry

def Linger.Display.Status.mark : Status.Attention → Char := sorry

def Linger.Display.Status.icon : Status.State → Char := sorry

def Linger.Display.Status.legend : List String := sorry

def Linger.Display.Status.summary : List Status.Attention → String := sorry

def Linger.Display.Status.attentionName : Status.Attention → String := sorry

def Linger.Display.Status.ofAttentionName : String → Status.Attention := sorry

def Linger.Display.Status.name : Status.State → String := sorry

def Linger.Display.Status.ofName : String → Status.State := sorry

def Linger.Display.Listing.rowFields : String → List (String × String) → List (String × String) :=
  sorry

def Linger.Display.Listing.rowStatus : Listing.Row → Status.Status := sorry

def Linger.Display.Listing.terminalListing :
    Bool → Option Nat → List (List (String × String)) → List UInt8 := sorry

def Linger.Display.Listing.rowText :
    Option Nat → Listing.Layout → List (String × String) → List Char := sorry

def Linger.Display.Listing.columns : Listing.Layout → List (String × String) → List (List Char) :=
  sorry

def Linger.Display.Listing.cells : List (String × String) → List String := sorry

def Linger.Display.Listing.caption : List (String × String) → String := sorry

def Linger.Display.Listing.program : List (String × String) → String := sorry

def Linger.Display.Listing.porcelain : List (List (String × String)) → String := sorry

def Linger.Display.View.sort {α : Type} : (α → Status.Status) → List α → List α := sorry

def Linger.Display.View.before : String → String → Bool := sorry

def Linger.Display.View.hidden : List String → Nat × List (String × Nat) := sorry

def Linger.Display.Title.compose : String → String → String → Nat → String := sorry

def Linger.Display.Alert.announce :
    Option (List (String × Status.Attention)) →
      List (String × Status.Attention) → String → List String := sorry

def Linger.Display.Alert.notification : String → String → List UInt8 := sorry

def Linger.Session.Build.number : Nat := sorry

def Linger.Session.State : Type := sorry

def Linger.Session.State.boot : Vt.Vt → List (String × String) → List (String × String) → State :=
  sorry

def Linger.Session.Claim.enters : Bool → Bool → Bool := sorry

def Linger.Session.Locks.release : Session.Records → String → Session.Records := sorry

def Linger.Session.Names.entryFile : String → String := sorry

def Linger.Session.Names.entryName : String → Option String := sorry

def Linger.Session.ending : List Linger.Session.Stop.Send := sorry

def Linger.Session.drainTimeoutMs : Nat := sorry

def Linger.Session.pollTimeout : Nat → List Nat → Int32 := sorry

def Linger.Session.Offloop.ask {R W : Type} : Offloop R W → W → Offloop R W × Option W := sorry

def Linger.Session.Offloop.done {R W : Type} : Offloop R W → Offloop R W × Option W := sorry

def Linger.Session.step : State → Event → State × List (Effect Replay.Plan) := sorry

def Linger.Session.State.client? : State → Nat → Option Client := sorry

def Linger.Session.State.terminal : State → Vt.Vt := sorry

def Linger.Session.State.roster : State → List Client := sorry

def Linger.Session.State.fieldList : State → List (String × String) := sorry

def Linger.Session.State.scanner : State → Mediation.Scan := sorry

def Linger.Session.State.seen : State → Seen := sorry

def Linger.Session.State.owned : State → Owned := sorry

def Linger.Session.State.nextTick : State → Option Nat := sorry

def Linger.Session.infoText : State → List UInt8 := sorry

def Linger.Session.infoFields : State → List (String × String) := sorry

def Linger.Session.outcomeFields : Outcome → List (String × String) := sorry

def Linger.Session.endingFields : Ending → List (String × String) := sorry

def Linger.Session.Wire.encode : Wire.Msg → List UInt8 := sorry

def Linger.Session.Wire.Decoder.feed : Wire.Decoder → List UInt8 → Wire.Decoder × List Wire.Msg :=
  sorry

def Linger.Session.Wire.inputFrames : List UInt8 → List Wire.Msg := sorry

def Linger.Session.Wire.admits : Option Nat → Bool := sorry

def Linger.Session.Wire.named : List (String × String) → List (String × String) := sorry

def Linger.Session.Record.encode : Record → List UInt8 := sorry

def Linger.Session.Record.answer : Option (List UInt8) → Option Ending := sorry

def Linger.Session.bootVt : Option Vt.Vt → Vt.Vt := sorry

def Linger.Session.Driver.run :
    {m : Type → Type} →
      [Monad m] →
      {World : Type} →
      (State → World → (eff : Effect Replay.Plan) → m (World × Driver.Reply eff)) →
        Driver.Result State World → List Event → m (Driver.Result State World) := sorry

def Linger.Session.Checkpoint.saveBytes : Checkpoint.Ckpt Vt.Vt → ByteArray := sorry

def Linger.Session.Checkpoint.loadBytes : ByteArray → Option (Checkpoint.Ckpt Vt.Vt) := sorry

def Linger.Session.Handoff.encode : State → Handoff.World → List UInt8 := sorry

def Linger.Session.Handoff.decode : List UInt8 → Option (State × Handoff.World) := sorry

def Linger.Session.Handoff.load : List UInt8 → Option (State × Handoff.World) := sorry

def Linger.Session.Handoff.kept : Handoff.World → List Nat := sorry

def Linger.Session.Upgrade.takes : List UInt8 → Bool := sorry

def Linger.Session.Upgrade.proceeds : Option (List Nat) → Option Bool → Bool := sorry

def Linger.Session.Start.plan : (live saved : Bool) → Start.Plan := sorry

def Linger.Session.Start.result : Bool → Bool → Option Spawn.Failure → Start.Result := sorry

def Linger.Session.Start.programOf : String → List String → String × Array String := sorry

def Linger.Session.Start.proceeds : Bool → Bool := sorry

def Linger.Session.Start.answer : Bool → Bool → Start.Answer := sorry

def Linger.Session.Start.environment :
    String → String → List String → List (String × Option String) := sorry

def Linger.Session.Start.reset : Spawn.Reset := sorry

def Linger.Session.Start.failureStatus : Spawn.Failure → UInt8 := sorry

def Linger.Session.Start.metadata :
    (name pid created cmd dir : String) → Option String → List (String × String) := sorry

def Linger.Session.Start.started : String → List (String × String) := sorry

def Linger.Session.Names.resolve : Names.Table → String → Option String := sorry

def Linger.Session.Names.nameOf : Names.Table → String → Option String := sorry

def Linger.Session.Names.claim : Names.Table → String → String → Names.Table := sorry

def Linger.Session.Names.rename : Names.Table → String → String → String → Names.Table := sorry

def Linger.Session.Names.call : Names.Op → Names.Call := sorry

def Linger.Session.Names.Rename.plan : Bool → Bool → Bool → Bool → Names.Rename.Plan := sorry

def Linger.Session.Buf.Buf : Type := sorry

def Linger.Session.Buf.Buf.empty : Buf.Buf := sorry

def Linger.Session.Buf.bufOffer : (cap : Nat) → Buf.Buf → ByteArray → Buf.Buf × Bool := sorry

def Linger.Session.Buf.bufEnqueue : (cap : Nat) → Buf.Buf → ByteArray → Buf.Buf × Bool := sorry

def Linger.Session.Buf.bufAdvance : Buf.Buf → Nat → Buf.Buf := sorry

def Linger.Session.Buf.owedLen : Buf.Buf → Nat := sorry

def Linger.Session.Buf.writeFrom : Buf.Buf → ByteArray := sorry

def Linger.Selector.Picker.matchCount : Selector.Picker.State → Nat := sorry

def Linger.Selector.Picker.step : Selector.Picker.State → Selector.Key → Selector.Picker.Outcome :=
  sorry

def Linger.Selector.Picker.frame :
    Selector.Picker.State →
      Selector.Picker.Snapshot →
      (String → Status.Status) → Bool → Bool → Bool → Option Nat → Nat → Nat → List UInt8 := sorry

def Linger.Selector.Picker.frameRows :
    Selector.Picker.State →
      Selector.Picker.Snapshot →
      (String → Status.Status) → Bool → Bool → Bool → Option Nat → Nat → Nat → List (List UInt8) :=
  sorry

def Linger.Selector.Picker.enter :
    Selector.Picker.State →
      List String → Option String → List String → List (String × String) → Selector.Picker.State :=
  sorry

def Linger.Selector.Picker.relist :
    Selector.Picker.State → Bool → List String → List (String × String) → Selector.Picker.State :=
  sorry

def Linger.Selector.Picker.update : List (List UInt8) → List (List UInt8) → List UInt8 := sorry

def Linger.Selector.Picker.fetch : Bool → Selector.Picker.Event → Bool := sorry

def Linger.Selector.Picker.enterAnsi : List UInt8 := sorry

def Linger.Selector.Picker.exitAnsi : List UInt8 := sorry

def Linger.Selector.Picker.parseSnapshot : String → Except String Selector.Picker.Snapshot := sorry

def Linger.Selector.Picker.Snapshot.row :
    Selector.Picker.Snapshot → String → List (String × String) := sorry

def Linger.Import.Resurrect.listed :
    Session.Records → List Import.Resurrect.Pane → List Import.Resurrect.Pane := sorry

def Linger.Import.Resurrect.adopt :
    Session.Records → Import.Resurrect.Pane → Option String → Option (Checkpoint.Ckpt Vt.Vt) :=
  sorry

def Linger.Import.Resurrect.dismiss : Session.Records → String → Session.Records := sorry

def Linger.Import.Resurrect.dismissal : Session.Record := sorry

def Linger.Import.Resurrect.captureLimit : Nat := sorry

def Linger.Import.Resurrect.captureBytes : String → List UInt8 := sorry

def Linger.Import.Resurrect.checkpoint :
    Import.Resurrect.Pane → Option String → Checkpoint.Ckpt Vt.Vt := sorry

namespace Linger

theorem clients_see_screen :
    ClientsSeeScreen State.boot Handoff.load Session.step State.client? State.roster State.terminal
      State.scanner Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish
      Replay.start Wire.Decoder.feed := by
  sorry

@[kills clients_see_screen]
theorem clients_see_screen_rejects_blank :
    ¬ClientsSeeScreen State.boot Handoff.load (Session.without Effect.replays Session.step)
        State.client? State.roster State.terminal State.scanner Vt.Vt.colCount Vt.Vt.rowCount
        Vt.Vt.resize Mediation.feed Mediation.finish Replay.start Wire.Decoder.feed := by
  sorry

@[kills clients_see_screen]
theorem clients_see_screen_rejects_drop :
    ¬ClientsSeeScreen State.boot Handoff.load (Session.without Effect.rendered Session.step)
        State.client? State.roster State.terminal State.scanner Vt.Vt.colCount Vt.Vt.rowCount
        Vt.Vt.resize Mediation.feed Mediation.finish Replay.start Wire.Decoder.feed := by
  sorry

theorem screen_is_output :
    ScreenIsOutput State.boot Handoff.load Session.step State.terminal State.scanner Vt.Vt.feed
      Vt.Vt.resize Mediation.feed := by
  sorry

@[kills screen_is_output]
theorem screen_is_output_rejects_muted :
    ¬ScreenIsOutput State.boot Handoff.load (mutesScreen Session.step) State.terminal State.scanner
        Vt.Vt.feed Vt.Vt.resize Mediation.feed := by
  sorry

theorem program_hears_exactly :
    HearsExactly State.boot Handoff.load Session.step State.client? State.roster State.terminal
      State.scanner Vt.Vt.getModes Mediation.feed Wire.Decoder.feed := by
  sorry

@[kills program_hears_exactly]
theorem program_hears_exactly_rejects_raw :
    ¬HearsExactly State.boot Handoff.load (forwardsRaw Session.step) State.client? State.roster
        State.terminal State.scanner Vt.Vt.getModes Mediation.feed Wire.Decoder.feed := by
  sorry

@[kills program_hears_exactly]
theorem program_hears_exactly_rejects_unanswered :
    ¬HearsExactly State.boot Handoff.load (unanswering Session.step) State.client? State.roster
        State.terminal State.scanner Vt.Vt.getModes Mediation.feed Wire.Decoder.feed := by
  sorry

theorem queue_exact (reads : Pty.Mode → ByteArray → ByteArray) (delivers : Pty.Delivers reads) :
    Buf.QueueExact Buf.Buf.empty Buf.bufOffer Buf.bufEnqueue Buf.bufAdvance Buf.owedLen
      Buf.writeFrom reads := by
  sorry

@[kills queue_exact]
theorem queue_exact_rejects_prefix :
    ¬∀ (reads : Pty.Mode → ByteArray → ByteArray),
        Pty.Delivers reads →
          Buf.QueueExact Buf.Buf.empty (Buf.keepsPrefix Buf.bufOffer Buf.owedLen) Buf.bufEnqueue
            Buf.bufAdvance Buf.owedLen Buf.writeFrom reads := by
  sorry

@[kills queue_exact]
theorem queue_exact_rejects_refusing :
    ¬∀ (reads : Pty.Mode → ByteArray → ByteArray),
        Pty.Delivers reads →
          Buf.QueueExact Buf.Buf.empty Buf.refusesAll Buf.bufEnqueue Buf.bufAdvance Buf.owedLen
            Buf.writeFrom reads := by
  sorry

@[kills queue_exact]
theorem queue_exact_rejects_uncut :
    ¬∀ (reads : Pty.Mode → ByteArray → ByteArray),
        Pty.Delivers reads →
          Buf.QueueExact Buf.Buf.empty Buf.bufOffer (Buf.uncut Buf.bufEnqueue) Buf.bufAdvance
            Buf.owedLen Buf.writeFrom reads := by
  sorry

theorem one_owner (grant : Claim.State → Nat → Nat → Bool) (exclusive : Claim.Exclusive grant)
    {s : Claim.State} (reached : Claim.Reachable grant Claim.enters s) {a b resource : Nat}
    {left right : Claim.Lease} (ha : s.active a = some left) (hb : s.active b = some right)
    (leftUses : left.Uses resource) (rightUses : right.Uses resource) : a = b := by sorry

@[kills one_owner]
theorem one_owner_rejects_socket :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          ∀ {s : Claim.State},
            Claim.Reachable grant (fun (socket _ : Bool) => socket) s →
              ∀ {a b resource : Nat} {left right : Claim.Lease},
                s.active a = some left →
                  s.active b = some right → left.Uses resource → right.Uses resource → a = b := by
  sorry

@[witness one_owner]
theorem one_owner_applies :
    ∃ (grant : Session.Claim.State → Nat → Nat → Bool) (_ : Session.Claim.Exclusive grant) (s :
      Session.Claim.State), Session.Claim.Reachable grant Session.Claim.enters s := by
  sorry

theorem names_one_to_one (t : Names.Table) (wf : Names.Wf t) (a b id : String) :
    (Names.resolve t a = some id → Names.resolve t b = some id → a = b) ∧
      (Names.resolve t a = some id ↔ Names.nameOf t id = some a) ∧
      Names.resolve [] a = Name.check a := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_stale :
    ¬∀ (t : Names.Table),
        Names.Wf t →
          ∀ (a b id : String),
            (Names.resolveStale t a = some id → Names.resolveStale t b = some id → a = b) ∧
              (Names.resolveStale t a = some id ↔ Names.nameOf t id = some a) ∧
              Names.resolveStale [] a = Name.check a := by
  sorry

theorem rename_moves (t : Names.Table) (wf : Names.Wf t) (old new id : String)
    (found : Names.resolve t old = some id) (free : t.lookup new = none) (other : old ≠ new) :
    Names.Wf (Names.rename t old new id) ∧
      Names.resolve (Names.rename t old new id) new = some id ∧
      Names.resolve (Names.rename t old new id) old ≠ some id ∧
      ∀ n, n ≠ old → n ≠ new → Names.resolve (Names.rename t old new id) n = Names.resolve t n := by
  sorry

@[kills rename_moves]
theorem rename_moves_rejects_reid :
    ¬∀ (t : Names.Table),
        Names.Wf t →
          ∀ (old new id : String),
            Names.resolve t old = some id →
              t.lookup new = none →
              old ≠ new →
              Names.Wf (Names.renameReid t old new id) ∧
                Names.resolve (Names.renameReid t old new id) new = some id ∧
                Names.resolve (Names.renameReid t old new id) old ≠ some id ∧
                ∀ n,
                  n ≠ old →
                    n ≠ new →
                    Names.resolve (Names.renameReid t old new id) n = Names.resolve t n := by
  sorry

@[witness rename_moves]
theorem rename_moves_applies :
    ∃ (t : Session.Names.Table) (_ : Session.Names.Wf t) (old : String) (_ : String) (id : String),
      Session.Names.resolve t old = some id := by
  sorry

theorem claim_fresh (t : Names.Table) (wf : Names.Wf t) (name id : String)
    (unnamed : Names.resolve t name = none) (fresh : Names.Fresh id) (unused : id ∉ t.map (·.2)) :
    Names.Wf (Names.claim t name id) ∧
      Names.resolve (Names.claim t name id) name = some id ∧
      ∀ n, n ≠ name → Names.resolve (Names.claim t name id) n = Names.resolve t n := by
  sorry

@[kills claim_fresh]
theorem claim_fresh_rejects_self :
    ¬∀ (t : Names.Table),
        Names.Wf t →
          ∀ (name id : String),
            Names.resolve t name = none →
              Names.Fresh id →
              id ∉ t.map (·.2) →
              Names.Wf (Names.claimSelf t name id) ∧
                Names.resolve (Names.claimSelf t name id) name = some id ∧
                ∀ n,
                  n ≠ name → Names.resolve (Names.claimSelf t name id) n = Names.resolve t n := by
  sorry

@[witness claim_fresh]
theorem claim_fresh_applies :
    ∃ (t : Session.Names.Table) (_ : Session.Names.Wf t) (name : String) (_ : String),
      Session.Names.resolve t name = none := by
  sorry

theorem nameOf_shown (t : Names.Table) (id name : String) (shown : Names.nameOf t id = some name) :
    (name, id) ∈ t ∨ Name.check id = some name := by sorry

@[kills nameOf_shown]
theorem nameOf_shown_rejects_bare :
    ¬∀ (t : Names.Table) (id name : String),
        Names.nameOfBare t id = some name → (name, id) ∈ t ∨ Name.check id = some name := by
  sorry

@[witness nameOf_shown]
theorem nameOf_shown_applies :
    ∃ (t : Session.Names.Table) (id : String) (name : String),
      Session.Names.nameOf t id = some name := by
  sorry

theorem rename_plan (valid oldHeld older newHeld : Bool) :
    (Names.Rename.plan valid oldHeld older newHeld = .move ↔
        valid = true ∧ oldHeld = true ∧ newHeld = false ∧ older = false) ∧
      (Names.Rename.plan valid oldHeld older newHeld = .refuse .invalid ↔ valid = false) ∧
      (Names.Rename.plan valid oldHeld older newHeld = .refuse .missing ↔
        valid = true ∧ oldHeld = false) ∧
      (Names.Rename.plan valid oldHeld older newHeld = .refuse .taken ↔
        valid = true ∧ oldHeld = true ∧ newHeld = true) ∧
      (Names.Rename.plan valid oldHeld older newHeld = .refuse .older ↔
        valid = true ∧ oldHeld = true ∧ newHeld = false ∧ older = true) := by
  sorry

@[kills rename_plan]
theorem rename_plan_rejects_move :
    ¬∀ (valid oldHeld older newHeld : Bool),
        ((fun (_ _ _ _ : Bool) => Names.Rename.Plan.move) valid oldHeld older newHeld = .move ↔
            valid = true ∧ oldHeld = true ∧ newHeld = false ∧ older = false) ∧
          ((fun (_ _ _ _ : Bool) => Names.Rename.Plan.move) valid oldHeld older newHeld =
              .refuse .invalid ↔
            valid = false) ∧
          ((fun (_ _ _ _ : Bool) => Names.Rename.Plan.move) valid oldHeld older newHeld =
              .refuse .missing ↔
            valid = true ∧ oldHeld = false) ∧
          ((fun (_ _ _ _ : Bool) => Names.Rename.Plan.move) valid oldHeld older newHeld =
              .refuse .taken ↔
            valid = true ∧ oldHeld = true ∧ newHeld = true) ∧
          ((fun (_ _ _ _ : Bool) => Names.Rename.Plan.move) valid oldHeld older newHeld =
              .refuse .older ↔
            valid = true ∧ oldHeld = true ∧ newHeld = false ∧ older = true) := by
  sorry

theorem one_name
    (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat))
    (noReplace : Os.Place.NoReplace placed) (first second : Names.Op) (names : String → Option Nat)
    (src src' dst : String) (file : Nat) (named : names src = some file)
    {after : String → Option Nat}
    (placedFirst : (Names.call first).run placed names src dst = some after) :
    after dst = some file ∧ (Names.call second).run placed after src' dst = none := by sorry

@[kills one_name]
theorem one_name_rejects_replace :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          ∀ (first second : Names.Op) (names : String → Option Nat) (src src' dst : String)
            (file : Nat),
            names src = some file →
              ∀ {after : String → Option Nat},
                ((fun (_ : Names.Op) => Names.Call.replace) first).run placed names src dst =
                    some after →
                  after dst = some file ∧
                    ((fun (_ : Names.Op) => Names.Call.replace) second).run placed after src' dst =
                      none := by
  sorry

@[witness one_name]
theorem one_name_applies :
    ∃ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)) (_ :
      Os.Place.NoReplace placed) (first : Session.Names.Op) (_ : Session.Names.Op) (names :
      String → Option Nat) (src : String) (_ : String) (dst : String) (file : Nat) (_ :
      names src = some file) (after : String → Option Nat),
      Session.Names.Call.run placed (Session.Names.call first) names src dst = some after := by
  sorry

theorem fields_from_owners (reportedFg seenFg : UInt32 → Option Foreground)
    (foreground : Pty.Foreground reportedFg seenFg) (reportedEcho setEcho : UInt32 → Option Bool)
    (echo : Pty.Echo reportedEcho setEcho) (received : Nat → List (List UInt8) → List (List UInt8))
    (whole : Os.Dgram.Whole received) :
    App.FieldsFromOwners App.Fields.table State.boot Handoff.load Session.step State.fieldList
      Session.infoFields State.owned State.seen State.terminal State.scanner State.roster
      State.client? Wire.Decoder.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg
      reportedEcho setEcho received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_named_twice :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.Fields.namedTwice State.boot Handoff.load Session.step
                    State.fieldList Session.infoFields State.owned State.seen State.terminal
                    State.scanner State.roster State.client? Wire.Decoder.feed Mediation.feed
                    Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_reset :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.Fields.table State.boot Handoff.load
                    (fun (s : State) (_ : Event) =>
                      (State.boot s.terminal [] [], ([] : List (Effect Replay.Plan))))
                    State.fieldList Session.infoFields State.owned State.seen State.terminal
                    State.scanner State.roster State.client? Wire.Decoder.feed Mediation.feed
                    Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_reboot :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.Fields.table State.boot Handoff.load
                    (fun (_ : State) (_ : Event) =>
                      (State.boot (Vt.Vt.init 1 1) [] [], ([] : List (Effect Replay.Plan))))
                    State.fieldList Session.infoFields State.owned State.seen State.terminal
                    State.scanner State.roster State.client? Wire.Decoder.feed Mediation.feed
                    Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_rung :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.Fields.table State.boot Handoff.load
                    (fun (s : State) (_ : Event) => Session.step s (.ptyOut [0x07])) State.fieldList
                    Session.infoFields State.owned State.seen State.terminal State.scanner
                    State.roster State.client? Wire.Decoder.feed Mediation.feed Vt.Vt.windowTitle
                    reportedFg seenFg reportedEcho setEcho received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_output :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.Fields.table State.boot Handoff.load
                    (Session.outputNotifies Session.step) State.fieldList Session.infoFields
                    State.owned State.seen State.terminal State.scanner State.roster State.client?
                    Wire.Decoder.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg
                    reportedEcho setEcho received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_forgotten :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.Fields.table State.boot Handoff.load
                    (Session.forgetsProgress Session.step) State.fieldList Session.infoFields
                    State.owned State.seen State.terminal State.scanner State.roster State.client?
                    Wire.Decoder.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg
                    reportedEcho setEcho received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_unreported :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.Fields.table State.boot Handoff.load Session.step
                    State.fieldList (fun (_ : State) => ([] : List (String × String))) State.owned
                    State.seen State.terminal State.scanner State.roster State.client?
                    Wire.Decoder.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg
                    reportedEcho setEcho received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_counted :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.Fields.table State.boot Handoff.load Session.step
                    State.fieldList (fun (s : State) => [("title", toString s.roster.length)])
                    State.owned State.seen State.terminal State.scanner State.roster State.client?
                    Wire.Decoder.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg
                    reportedEcho setEcho received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_window :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.Fields.table State.boot Handoff.load Session.step
                    State.fieldList Session.infoFields State.owned
                    (Seen.windowed Session.infoFields State.seen) State.terminal State.scanner
                    State.roster State.client? Wire.Decoder.feed Mediation.feed Vt.Vt.windowTitle
                    reportedFg seenFg reportedEcho setEcho received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_error_working :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.Fields.table State.boot Handoff.load Session.step
                    State.fieldList Session.infoFields State.owned (Seen.errorWorks State.seen)
                    State.terminal State.scanner State.roster State.client? Wire.Decoder.feed
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_pause_working :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.Fields.table State.boot Handoff.load Session.step
                    State.fieldList Session.infoFields State.owned (Seen.pauseWorks State.seen)
                    State.terminal State.scanner State.roster State.client? Wire.Decoder.feed
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_any_output :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.Fields.table State.boot Handoff.load Session.step
                    State.fieldList Session.infoFields State.owned
                    (Seen.anyOutput Session.infoFields State.seen) State.terminal State.scanner
                    State.roster State.client? Wire.Decoder.feed Mediation.feed Vt.Vt.windowTitle
                    reportedFg seenFg reportedEcho setEcho received := by
  sorry

theorem started_by_kept (vt vt' : Vt.Vt) (starter name pid created cmd dir pid' created' : String)
    (saved saved' : Option String) (evs evs' : List Event) :
    (Session.infoFields
              (Session.trace Session.step
                  (State.boot vt (Start.started starter)
                    (Start.metadata name pid created cmd dir saved))
                  evs).1).lookup
          "started_by" =
        some starter ∧
      (Session.infoFields
              (Session.trace Session.step
                  (State.boot vt'
                    (Session.trace Session.step
                        (State.boot vt (Start.started starter)
                          (Start.metadata name pid created cmd dir saved))
                        evs).1.fieldList
                    (Start.metadata name pid' created' cmd dir saved'))
                  evs').1).lookup
          "started_by" =
        some starter := by
  sorry

@[kills started_by_kept]
theorem started_by_kept_rejects_rewritten :
    ¬∀ (vt vt' : Vt.Vt) (starter name pid created cmd dir pid' created' : String)
        (saved saved' : Option String) (evs evs' : List Event),
        (Session.infoFields
                  (Session.trace
                      (Session.rewritten
                        (fun (s : State) => State.boot s.terminal (Start.started "attach") [])
                        Session.step)
                      (State.boot vt (Start.started starter)
                        (Start.metadata name pid created cmd dir saved))
                      evs).1).lookup
              "started_by" =
            some starter ∧
          (Session.infoFields
                  (Session.trace
                      (Session.rewritten
                        (fun (s : State) => State.boot s.terminal (Start.started "attach") [])
                        Session.step)
                      (State.boot vt'
                        (Session.trace
                            (Session.rewritten
                              (fun (s : State) => State.boot s.terminal (Start.started "attach") [])
                              Session.step)
                            (State.boot vt (Start.started starter)
                              (Start.metadata name pid created cmd dir saved))
                            evs).1.fieldList
                        (Start.metadata name pid' created' cmd dir saved'))
                      evs').1).lookup
              "started_by" =
            some starter := by
  sorry

theorem start_plan (live saved : Bool) :
    (Start.plan live saved = .take ↔ live = false ∧ saved = false) ∧
      (Start.plan live saved = .running ↔ live = true) ∧
      (Start.plan live saved = .saved ↔ live = false ∧ saved = true) := by
  sorry

@[kills start_plan]
theorem start_plan_rejects_take :
    ¬∀ (live saved : Bool),
        ((fun (_ _ : Bool) => Start.Plan.take) live saved = .take ↔ live = false ∧ saved = false) ∧
          ((fun (_ _ : Bool) => Start.Plan.take) live saved = .running ↔ live = true) ∧
          ((fun (_ _ : Bool) => Start.Plan.take) live saved = .saved ↔
            live = false ∧ saved = true) := by
  sorry

theorem start_one_owner (live saved : Bool) (fails : Option Spawn.Failure) :
    (Start.result live saved fails = .started ↔ live = false ∧ saved = false ∧ fails = none) ∧
      (∀ plan,
        Start.result live saved fails = .held plan ↔ Start.plan live saved = plan ∧ plan ≠ .take) ∧
      ∀ why,
        Start.result live saved fails = .failed why ↔
          live = false ∧ saved = false ∧ fails = some why := by
  sorry

@[kills start_one_owner]
theorem start_one_owner_rejects_saved :
    ¬∀ (live saved : Bool) (fails : Option Spawn.Failure),
        ((fun (live _ : Bool) (fails : Option Spawn.Failure) => Start.result live false fails) live
                saved fails =
              .started ↔
            live = false ∧ saved = false ∧ fails = none) ∧
          (∀ plan,
            (fun (live _ : Bool) (fails : Option Spawn.Failure) => Start.result live false fails)
                  live saved fails =
                .held plan ↔
              Start.plan live saved = plan ∧ plan ≠ .take) ∧
          ∀ why,
            (fun (live _ : Bool) (fails : Option Spawn.Failure) => Start.result live false fails)
                  live saved fails =
                .failed why ↔
              live = false ∧ saved = false ∧ fails = some why := by
  sorry

theorem writers_only (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat)
    (chunk : List UInt8) :
    (Session.reach State.boot Handoff.load Session.step o pre).all
          (fun s =>
            (!Rights.inert (s.client? id) ||
                (Session.step s (.bytes id chunk)).2.all (Effect.only id)) &&
              (s.client? id).all
                (fun c =>
                  !Unknown.only Wire.Decoder.feed c chunk ||
                    (Session.step s (.bytes id chunk)).2 ==
                      Unknown.refusals Wire.Decoder.feed c id chunk) &&
              ((Session.step s ev).1.client? id).map Rights.of ==
                Rights.after Wire.Decoder.feed s.client? s.roster.length ev id &&
              (Session.step s ev).2.filterMap Effect.ptySize ==
                Size.owed Wire.Decoder.feed s.client? s.roster
                  (s.terminal.colCount, s.terminal.rowCount) ev &&
              ((Session.step s (.bytes id chunk)).1.terminal.colCount,
                  (Session.step s (.bytes id chunk)).1.terminal.rowCount) ==
                Size.after Wire.Decoder.feed s.client? s.roster
                  (s.terminal.colCount, s.terminal.rowCount) (.bytes id chunk)) =
        true ∧
      (Session.reach State.boot Handoff.load Session.step o (pre ++ [.bytes id chunk])).map
          State.terminal =
        (Session.reach State.boot Handoff.load Session.step o pre).map
          (fun s =>
            bif
                Rights.inert (s.client? id) ||
                  (s.client? id).any (Unknown.only Wire.Decoder.feed · chunk) then
              s.terminal
            else (Session.step s (.bytes id chunk)).1.terminal) := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_kept :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8),
        (Session.reach State.boot Handoff.load (Session.keepsInput Session.step) o pre).all
              (fun s =>
                (!Rights.inert (s.client? id) ||
                    ((Session.keepsInput Session.step) s (.bytes id chunk)).2.all
                      (Effect.only id)) &&
                  (s.client? id).all
                    (fun c =>
                      !Unknown.only Wire.Decoder.feed c chunk ||
                        ((Session.keepsInput Session.step) s (.bytes id chunk)).2 ==
                          Unknown.refusals Wire.Decoder.feed c id chunk) &&
                  (((Session.keepsInput Session.step) s ev).1.client? id).map Rights.of ==
                    Rights.after Wire.Decoder.feed s.client? s.roster.length ev id &&
                  ((Session.keepsInput Session.step) s ev).2.filterMap Effect.ptySize ==
                    Size.owed Wire.Decoder.feed s.client? s.roster
                      (s.terminal.colCount, s.terminal.rowCount) ev &&
                  (((Session.keepsInput Session.step) s (.bytes id chunk)).1.terminal.colCount,
                      ((Session.keepsInput Session.step) s
                          (.bytes id chunk)).1.terminal.rowCount) ==
                    Size.after Wire.Decoder.feed s.client? s.roster
                      (s.terminal.colCount, s.terminal.rowCount) (.bytes id chunk)) =
            true ∧
          (Session.reach State.boot Handoff.load (Session.keepsInput Session.step) o
                  (pre ++ [.bytes id chunk])).map
              State.terminal =
            (Session.reach State.boot Handoff.load (Session.keepsInput Session.step) o pre).map
              (fun s =>
                bif
                    Rights.inert (s.client? id) ||
                      (s.client? id).any (Unknown.only Wire.Decoder.feed · chunk) then
                  s.terminal
                else ((Session.keepsInput Session.step) s (.bytes id chunk)).1.terminal) := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_watched :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8),
        (Session.reach State.boot Handoff.load (Session.watcherSizes Wire.Decoder.feed Session.step)
                  o pre).all
              (fun s =>
                (!Rights.inert (s.client? id) ||
                    ((Session.watcherSizes Wire.Decoder.feed Session.step) s
                          (.bytes id chunk)).2.all
                      (Effect.only id)) &&
                  (s.client? id).all
                    (fun c =>
                      !Unknown.only Wire.Decoder.feed c chunk ||
                        ((Session.watcherSizes Wire.Decoder.feed Session.step) s
                              (.bytes id chunk)).2 ==
                          Unknown.refusals Wire.Decoder.feed c id chunk) &&
                  (((Session.watcherSizes Wire.Decoder.feed Session.step) s ev).1.client? id).map
                      Rights.of ==
                    Rights.after Wire.Decoder.feed s.client? s.roster.length ev id &&
                  ((Session.watcherSizes Wire.Decoder.feed Session.step) s ev).2.filterMap
                      Effect.ptySize ==
                    Size.owed Wire.Decoder.feed s.client? s.roster
                      (s.terminal.colCount, s.terminal.rowCount) ev &&
                  (((Session.watcherSizes Wire.Decoder.feed Session.step) s
                          (.bytes id chunk)).1.terminal.colCount,
                      ((Session.watcherSizes Wire.Decoder.feed Session.step) s
                          (.bytes id chunk)).1.terminal.rowCount) ==
                    Size.after Wire.Decoder.feed s.client? s.roster
                      (s.terminal.colCount, s.terminal.rowCount) (.bytes id chunk)) =
            true ∧
          (Session.reach State.boot Handoff.load
                  (Session.watcherSizes Wire.Decoder.feed Session.step) o
                  (pre ++ [.bytes id chunk])).map
              State.terminal =
            (Session.reach State.boot Handoff.load
                  (Session.watcherSizes Wire.Decoder.feed Session.step) o pre).map
              (fun s =>
                bif
                    Rights.inert (s.client? id) ||
                      (s.client? id).any (Unknown.only Wire.Decoder.feed · chunk) then
                  s.terminal
                else
                  ((Session.watcherSizes Wire.Decoder.feed Session.step) s
                      (.bytes id chunk)).1.terminal) := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_unsized :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8),
        (Session.reach State.boot Handoff.load (Session.without Effect.resizes Session.step) o
                  pre).all
              (fun s =>
                (!Rights.inert (s.client? id) ||
                    ((Session.without Effect.resizes Session.step) s (.bytes id chunk)).2.all
                      (Effect.only id)) &&
                  (s.client? id).all
                    (fun c =>
                      !Unknown.only Wire.Decoder.feed c chunk ||
                        ((Session.without Effect.resizes Session.step) s (.bytes id chunk)).2 ==
                          Unknown.refusals Wire.Decoder.feed c id chunk) &&
                  (((Session.without Effect.resizes Session.step) s ev).1.client? id).map
                      Rights.of ==
                    Rights.after Wire.Decoder.feed s.client? s.roster.length ev id &&
                  ((Session.without Effect.resizes Session.step) s ev).2.filterMap Effect.ptySize ==
                    Size.owed Wire.Decoder.feed s.client? s.roster
                      (s.terminal.colCount, s.terminal.rowCount) ev &&
                  (((Session.without Effect.resizes Session.step) s
                          (.bytes id chunk)).1.terminal.colCount,
                      ((Session.without Effect.resizes Session.step) s
                          (.bytes id chunk)).1.terminal.rowCount) ==
                    Size.after Wire.Decoder.feed s.client? s.roster
                      (s.terminal.colCount, s.terminal.rowCount) (.bytes id chunk)) =
            true ∧
          (Session.reach State.boot Handoff.load (Session.without Effect.resizes Session.step) o
                  (pre ++ [.bytes id chunk])).map
              State.terminal =
            (Session.reach State.boot Handoff.load (Session.without Effect.resizes Session.step) o
                  pre).map
              (fun s =>
                bif
                    Rights.inert (s.client? id) ||
                      (s.client? id).any (Unknown.only Wire.Decoder.feed · chunk) then
                  s.terminal
                else
                  ((Session.without Effect.resizes Session.step) s
                      (.bytes id chunk)).1.terminal) := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_moded :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8),
        (Session.reach State.boot Handoff.load Session.step o pre).all
              (fun s =>
                (!Rights.inert (Session.watchesUnsized State.client? s id) ||
                    (Session.step s (.bytes id chunk)).2.all (Effect.only id)) &&
                  (Session.watchesUnsized State.client? s id).all
                    (fun c =>
                      !Unknown.only Wire.Decoder.feed c chunk ||
                        (Session.step s (.bytes id chunk)).2 ==
                          Unknown.refusals Wire.Decoder.feed c id chunk) &&
                  (Session.watchesUnsized State.client? (Session.step s ev).1 id).map Rights.of ==
                    Rights.after Wire.Decoder.feed (Session.watchesUnsized State.client? s)
                      s.roster.length ev id &&
                  (Session.step s ev).2.filterMap Effect.ptySize ==
                    Size.owed Wire.Decoder.feed (Session.watchesUnsized State.client? s) s.roster
                      (s.terminal.colCount, s.terminal.rowCount) ev &&
                  ((Session.step s (.bytes id chunk)).1.terminal.colCount,
                      (Session.step s (.bytes id chunk)).1.terminal.rowCount) ==
                    Size.after Wire.Decoder.feed (Session.watchesUnsized State.client? s) s.roster
                      (s.terminal.colCount, s.terminal.rowCount) (.bytes id chunk)) =
            true ∧
          (Session.reach State.boot Handoff.load Session.step o (pre ++ [.bytes id chunk])).map
              State.terminal =
            (Session.reach State.boot Handoff.load Session.step o pre).map
              (fun s =>
                bif
                    Rights.inert (Session.watchesUnsized State.client? s id) ||
                      (Session.watchesUnsized State.client? s id).any
                        (Unknown.only Wire.Decoder.feed · chunk) then
                  s.terminal
                else (Session.step s (.bytes id chunk)).1.terminal) := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_silent :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8),
        (Session.reach State.boot Handoff.load (Session.without Effect.refuses Session.step) o
                  pre).all
              (fun s =>
                (!Rights.inert (s.client? id) ||
                    ((Session.without Effect.refuses Session.step) s (.bytes id chunk)).2.all
                      (Effect.only id)) &&
                  (s.client? id).all
                    (fun c =>
                      !Unknown.only Wire.Decoder.feed c chunk ||
                        ((Session.without Effect.refuses Session.step) s (.bytes id chunk)).2 ==
                          Unknown.refusals Wire.Decoder.feed c id chunk) &&
                  (((Session.without Effect.refuses Session.step) s ev).1.client? id).map
                      Rights.of ==
                    Rights.after Wire.Decoder.feed s.client? s.roster.length ev id &&
                  ((Session.without Effect.refuses Session.step) s ev).2.filterMap Effect.ptySize ==
                    Size.owed Wire.Decoder.feed s.client? s.roster
                      (s.terminal.colCount, s.terminal.rowCount) ev &&
                  (((Session.without Effect.refuses Session.step) s
                          (.bytes id chunk)).1.terminal.colCount,
                      ((Session.without Effect.refuses Session.step) s
                          (.bytes id chunk)).1.terminal.rowCount) ==
                    Size.after Wire.Decoder.feed s.client? s.roster
                      (s.terminal.colCount, s.terminal.rowCount) (.bytes id chunk)) =
            true ∧
          (Session.reach State.boot Handoff.load (Session.without Effect.refuses Session.step) o
                  (pre ++ [.bytes id chunk])).map
              State.terminal =
            (Session.reach State.boot Handoff.load (Session.without Effect.refuses Session.step) o
                  pre).map
              (fun s =>
                bif
                    Rights.inert (s.client? id) ||
                      (s.client? id).any (Unknown.only Wire.Decoder.feed · chunk) then
                  s.terminal
                else
                  ((Session.without Effect.refuses Session.step) s
                      (.bytes id chunk)).1.terminal) := by
  sorry

theorem input_unrecorded (o : Origin Vt.Vt) (evs evs' : List Event)
    (framed : ∀ ev ∈ evs, Framed Wire.encode ev) (typed : Typed Wire.encode evs evs') :
    Session.reach State.boot Handoff.load Session.step o evs =
        Session.reach State.boot Handoff.load Session.step o evs' ∧
      (o.start State.boot Handoff.load).map
          (fun s => (Session.trace Session.step s evs).2.map Effect.blind) =
        (o.start State.boot Handoff.load).map
          (fun s => (Session.trace Session.step s evs').2.map Effect.blind) := by
  sorry

@[kills input_unrecorded]
theorem input_unrecorded_rejects_kept :
    ¬∀ (o : Origin Vt.Vt) (evs evs' : List Event),
        (∀ ev ∈ evs, Framed Wire.encode ev) →
          Typed Wire.encode evs evs' →
          Session.reach State.boot Handoff.load (Session.keepsInput Session.step) o evs =
              Session.reach State.boot Handoff.load (Session.keepsInput Session.step) o evs' ∧
            (o.start State.boot Handoff.load).map
                (fun s =>
                  (Session.trace (Session.keepsInput Session.step) s evs).2.map Effect.blind) =
              (o.start State.boot Handoff.load).map
                (fun s =>
                  (Session.trace (Session.keepsInput Session.step) s evs').2.map Effect.blind) := by
  sorry

@[witness input_unrecorded]
theorem input_unrecorded_applies :
    ∃ (_ : Session.Origin Vt.Vt) (evs : List Session.Event) (evs' : List Session.Event) (_ :
      ∀ (ev : Session.Event), ev ∈ evs → Session.Framed Session.Wire.encode ev),
      Session.Typed Session.Wire.encode evs evs' := by
  sorry

theorem listing_exact :
    App.ListingExact Listing.rowFields Listing.rowText Listing.caption Listing.program Status.mark
      Status.icon Status.ofAttentionName Status.ofName Terminal.Render.textChar
      Terminal.Vt.charWidth Listing.columns Listing.cells App.Serve.records Listing.porcelain
      ExactJSON.encodeLines Selector.Picker.parseSnapshot Selector.Picker.Snapshot.row
      Remote.targetValid Import.Resurrect.dismiss Import.Resurrect.listed Status.classify := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_reply :
    ¬App.ListingExact (fun (_ : String) (info : List (String × String)) => info) Listing.rowText
        Listing.caption Listing.program Status.mark Status.icon Status.ofAttentionName Status.ofName
        Terminal.Render.textChar Terminal.Vt.charWidth Listing.columns Listing.cells
        App.Serve.records Listing.porcelain ExactJSON.encodeLines Selector.Picker.parseSnapshot
        Selector.Picker.Snapshot.row Remote.targetValid Import.Resurrect.dismiss
        Import.Resurrect.listed Status.classify := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_every_field :
    ¬App.ListingExact Listing.rowFields
        (fun (_ : Option Nat) (_ : Listing.Layout) (info : List (String × String)) =>
          info.flatMap fun kv => kv.2.toList)
        Listing.caption Listing.program Status.mark Status.icon Status.ofAttentionName Status.ofName
        Terminal.Render.textChar Terminal.Vt.charWidth Listing.columns Listing.cells
        App.Serve.records Listing.porcelain ExactJSON.encodeLines Selector.Picker.parseSnapshot
        Selector.Picker.Snapshot.row Remote.targetValid Import.Resurrect.dismiss
        Import.Resurrect.listed Status.classify := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_described :
    ¬App.ListingExact Listing.rowFields Listing.rowText
        (fun (info : List (String × String)) => (info.lookup "description").getD "") Listing.program
        Status.mark Status.icon Status.ofAttentionName Status.ofName Terminal.Render.textChar
        Terminal.Vt.charWidth Listing.columns Listing.cells App.Serve.records Listing.porcelain
        ExactJSON.encodeLines Selector.Picker.parseSnapshot Selector.Picker.Snapshot.row
        Remote.targetValid Import.Resurrect.dismiss Import.Resurrect.listed Status.classify := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_overflow :
    ¬App.ListingExact Listing.rowFields
        (fun (_ : Option Nat) (_ : Listing.Layout) (info : List (String × String)) =>
          Status.mark (Status.ofAttentionName ((info.lookup "attention").getD "")) ::
            ' ' ::
            Status.icon (Status.ofName ((info.lookup "status").getD "")) ::
            ' ' ::
            (((info.lookup "name").getD "").toList.map Terminal.Render.textChar ++ ['…', '…', '…']))
        Listing.caption Listing.program Status.mark Status.icon Status.ofAttentionName Status.ofName
        Terminal.Render.textChar Terminal.Vt.charWidth Listing.columns Listing.cells
        App.Serve.records Listing.porcelain ExactJSON.encodeLines Selector.Picker.parseSnapshot
        Selector.Picker.Snapshot.row Remote.targetValid Import.Resurrect.dismiss
        Import.Resurrect.listed Status.classify := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_join :
    ¬App.ListingExact Listing.rowFields Listing.rowText Listing.caption Listing.program Status.mark
        Status.icon Status.ofAttentionName Status.ofName Terminal.Render.textChar
        Terminal.Vt.charWidth
        (fun (_ : Listing.Layout) (info : List (String × String)) =>
          [(String.intercalate " " (info.map (·.2))).toList])
        Listing.cells App.Serve.records Listing.porcelain ExactJSON.encodeLines
        Selector.Picker.parseSnapshot Selector.Picker.Snapshot.row Remote.targetValid
        Import.Resurrect.dismiss Import.Resurrect.listed Status.classify := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_all :
    ¬App.ListingExact Listing.rowFields Listing.rowText Listing.caption Listing.program Status.mark
        Status.icon Status.ofAttentionName Status.ofName Terminal.Render.textChar
        Terminal.Vt.charWidth Listing.columns
        (fun (info : List (String × String)) => [String.join (info.map (·.2))]) App.Serve.records
        Listing.porcelain ExactJSON.encodeLines Selector.Picker.parseSnapshot
        Selector.Picker.Snapshot.row Remote.targetValid Import.Resurrect.dismiss
        Import.Resurrect.listed Status.classify := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_tsv :
    ¬App.ListingExact Listing.rowFields Listing.rowText Listing.caption Listing.program Status.mark
        Status.icon Status.ofAttentionName Status.ofName Terminal.Render.textChar
        Terminal.Vt.charWidth Listing.columns Listing.cells App.Serve.records Listing.tsv
        ExactJSON.encodeLines Selector.Picker.parseSnapshot Selector.Picker.Snapshot.row
        Remote.targetValid Import.Resurrect.dismiss Import.Resurrect.listed Status.classify := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_own :
    ¬App.ListingExact Listing.rowFields Listing.rowText Listing.caption Listing.program Status.mark
        Status.icon Status.ofAttentionName Status.ofName Terminal.Render.textChar
        Terminal.Vt.charWidth Listing.columns Listing.cells App.Serve.records Listing.porcelain
        ExactJSON.encodeLines Selector.Picker.ownList Selector.Picker.Snapshot.row
        Remote.targetValid Import.Resurrect.dismiss Import.Resurrect.listed Status.classify := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_memory :
    ¬App.ListingExact Listing.rowFields Listing.rowText Listing.caption Listing.program Status.mark
        Status.icon Status.ofAttentionName Status.ofName Terminal.Render.textChar
        Terminal.Vt.charWidth Listing.columns Listing.cells App.Serve.records Listing.porcelain
        ExactJSON.encodeLines Selector.Picker.parseSnapshot Selector.Picker.Snapshot.row
        Remote.targetValid (fun (records : Session.Records) (_ : String) => records)
        Import.Resurrect.listed Status.classify := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_single :
    ¬App.ListingExact Listing.rowFields Listing.rowText Listing.caption Listing.program Status.mark
        Status.icon Status.ofAttentionName Status.ofName Terminal.Render.textChar
        Terminal.Vt.charWidth Listing.columns Listing.cells App.Serve.records Listing.porcelain
        ExactJSON.encodeLines Selector.Picker.parseSnapshot Selector.Picker.Snapshot.row
        Remote.targetValid Import.Resurrect.dismiss Import.Resurrect.listed
        (Status.single Status.classify) := by
  sorry

theorem chooser_explicit :
    Selector.Picker.Explicit Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
      Selector.Picker.matchCount View.hidden := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_fixed :
    ¬Selector.Picker.Explicit
        (fun (_ : Selector.Picker.State) (_ : Selector.Key) => Selector.Picker.Outcome.attach "s")
        Selector.Picker.enter Selector.Picker.relist Selector.Picker.matchCount View.hidden := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_empty :
    ¬Selector.Picker.Explicit
        (fun (_ : Selector.Picker.State) (_ : Selector.Key) => Selector.Picker.Outcome.create "")
        Selector.Picker.enter Selector.Picker.relist Selector.Picker.matchCount View.hidden := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_any :
    ¬Selector.Picker.Explicit
        (Selector.Picker.createsAny Selector.Picker.step Selector.Picker.matchCount)
        Selector.Picker.enter Selector.Picker.relist Selector.Picker.matchCount View.hidden := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_eof :
    ¬Selector.Picker.Explicit (Selector.Picker.eofCancels Selector.Picker.step)
        Selector.Picker.enter Selector.Picker.relist Selector.Picker.matchCount View.hidden := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_cancel :
    ¬Selector.Picker.Explicit
        (fun (_ : Selector.Picker.State) (_ : Selector.Key) => Selector.Picker.Outcome.cancel)
        Selector.Picker.enter Selector.Picker.relist Selector.Picker.matchCount View.hidden := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_clamped :
    ¬Selector.Picker.Explicit (Selector.Picker.clamped Selector.Picker.step) Selector.Picker.enter
        Selector.Picker.relist Selector.Picker.matchCount View.hidden := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_length :
    ¬Selector.Picker.Explicit Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        (fun (s : Selector.Picker.State) => s.query.length) View.hidden := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_short :
    ¬Selector.Picker.Explicit Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.matchCount (fun (_ : List String) => (1, [("a", 0)])) := by
  sorry

theorem route_exact (args : List String) : App.Entry.route args = App.Entry.Route.of args := by
  sorry

@[kills route_exact]
theorem route_exact_rejects_selector :
    ¬∀ (args : List String),
        (fun (args : List String) => App.Entry.Route.session args) args =
          App.Entry.Route.of args := by
  sorry

theorem op_meaning (args argv : List String) (request : Api.Request) (found : Api.Found) :
    App.Entry.route args = .session argv →
      App.Api.parse argv = some request →
      (App.Commands.lookup (argv.headD "")).map (·.op) = some request.op ∧
        App.Api.plan request = request.act ∧
        (request.op.finds found = true → App.Api.answer found = found.answer) := by
  sorry

@[kills op_meaning]
theorem op_meaning_rejects_crossed :
    ¬∀ (args argv : List String) (request : Api.Request) (found : Api.Found),
        App.Entry.route args = .session argv →
          App.Api.parse argv = some request →
          (App.Commands.lookup (argv.headD "")).map (·.op) = some request.op ∧
            Api.Request.crossed request = request.act ∧
            (request.op.finds found = true → App.Api.answer found = found.answer) := by
  sorry

@[kills op_meaning]
theorem op_meaning_rejects_outside :
    ¬∀ (args argv : List String) (request : Api.Request) (found : Api.Found),
        App.Entry.route args = .session argv →
          App.Api.parse argv = some request →
          (App.Commands.lookup (argv.headD "")).map (·.op) = some request.op ∧
            App.Api.plan request = request.act ∧
            (request.op.finds found = true →
              (fun (_ : Api.Found) => Os.Answer.timedOut) found = found.answer) := by
  sorry

@[witness op_meaning]
theorem op_meaning_applies :
    ∃ (args : List String) (argv : List String) (request : App.Api.Request) (_ : App.Api.Found) (_ :
      App.Entry.route args = App.Entry.Route.session argv), App.Api.parse argv = some request := by
  sorry

theorem said_rendered (said : Api.Said) :
    App.Api.Said.render said =
      (if said.fresh then "\r\n" else "") ++ "linger: " ++ said.text ++ "\n" := by
  sorry

@[kills said_rendered]
theorem said_rendered_rejects_bare :
    ¬∀ (said : Api.Said),
        (fun (said : Api.Said) => said.text ++ "\n") said =
          (if said.fresh then "\r\n" else "") ++ "linger: " ++ said.text ++ "\n" := by
  sorry

theorem commands_minimal :
    (∀ op : App.Commands.Op,
        ∃ word,
          (App.Commands.lookup word).map (·.op) = some op ∧
            ∀ other, (App.Commands.lookup other).map (·.op) = some op → other = word) ∧
      App.Commands.table.map (·.op) = App.Commands.Op.all ∧
      App.Commands.helpLines = App.Commands.table.map App.Commands.helpLine ∧
      ∀ command ∈ App.Commands.table,
        App.Commands.lookup command.word = some command ∧
          ∃ rest, App.Commands.helpLine command = command.word ++ " " ++ rest := by
  sorry

@[kills commands_minimal]
theorem commands_minimal_rejects_aliased :
    ¬((∀ op : App.Commands.Op,
          ∃ word,
            ((fun (word : String) => App.Commands.aliased.find? fun command => command.word == word)
                      word).map
                  (·.op) =
                some op ∧
              ∀ other,
                ((fun (word : String) =>
                            App.Commands.aliased.find? fun command => command.word == word)
                          other).map
                      (·.op) =
                    some op →
                  other = word) ∧
        App.Commands.table.map (·.op) = App.Commands.Op.all ∧
        App.Commands.helpLines = App.Commands.table.map App.Commands.helpLine ∧
        ∀ command ∈ App.Commands.table,
          (fun (word : String) => App.Commands.aliased.find? fun command => command.word == word)
                command.word =
              some command ∧
            ∃ rest, App.Commands.helpLine command = command.word ++ " " ++ rest) := by
  sorry

theorem serve_renders_api (call : Serve.Call) (request : Api.Request) (bytes : List UInt8)
    (found : Api.Found) (shows : Serve.Shows) :
    (App.Serve.Call.request? call = .ok (request, bytes) ↔
        App.Api.parse call.words = some request ∧ call.input = some bytes) ∧
      (App.Serve.Call.request? call = .ok (request, bytes) →
        (Serve.methods.lookup call.method).map (·.1) = some request.op) ∧
      App.Serve.result found shows =
        Serve.Result.json
          { toShows := shows, answer := Serve.answerName (App.Api.answer found),
            code := (App.Api.answer found).code.toNat } := by
  sorry

@[kills serve_renders_api]
theorem serve_renders_api_rejects_crossed :
    ¬∀ (call : Serve.Call) (request : Api.Request) (bytes : List UInt8) (found : Api.Found)
        (shows : Serve.Shows),
        ((fun (call : Serve.Call) => App.Serve.Call.request? call.crossed) call =
              .ok (request, bytes) ↔
            App.Api.parse call.words = some request ∧ call.input = some bytes) ∧
          ((fun (call : Serve.Call) => App.Serve.Call.request? call.crossed) call =
              .ok (request, bytes) →
            (Serve.methods.lookup call.method).map (·.1) = some request.op) ∧
          App.Serve.result found shows =
            Serve.Result.json
              { toShows := shows, answer := Serve.answerName (App.Api.answer found),
                code := (App.Api.answer found).code.toNat } := by
  sorry

@[kills serve_renders_api]
theorem serve_renders_api_rejects_outside :
    ¬∀ (call : Serve.Call) (request : Api.Request) (bytes : List UInt8) (found : Api.Found)
        (shows : Serve.Shows),
        (App.Serve.Call.request? call = .ok (request, bytes) ↔
            App.Api.parse call.words = some request ∧ call.input = some bytes) ∧
          (App.Serve.Call.request? call = .ok (request, bytes) →
            (Serve.methods.lookup call.method).map (·.1) = some request.op) ∧
          (fun (_ : Api.Found) (shows : Serve.Shows) =>
                Serve.Result.json { toShows := shows, answer := "done", code := 0 })
              found shows =
            Serve.Result.json
              { toShows := shows, answer := Serve.answerName (App.Api.answer found),
                code := (App.Api.answer found).code.toNat } := by
  sorry

theorem methods_read :
    @ExactJSON.LawfulValue Serve.Method ⟨Serve.Method.json⟩ App.Serve.Method.reader := by sorry

@[kills methods_read]
theorem methods_read_rejects_crossed :
    ¬@ExactJSON.LawfulValue Serve.Method ⟨Serve.Method.json⟩
        (Serve.Method.crossed App.Serve.Method.reader) := by
  sorry

theorem serve_reads_any_spelling (bytes : ByteArray) :
    App.Serve.readLine bytes = ExactJSON.Value.read Listing.depth bytes := by sorry

@[kills serve_reads_any_spelling]
theorem serve_reads_any_spelling_rejects_strict :
    ¬∀ (bytes : ByteArray),
        (fun (bytes : ByteArray) => ExactJSON.Value.readCanonical Listing.depth bytes) bytes =
          ExactJSON.Value.read Listing.depth bytes := by
  sorry

theorem serve_refuses_unread (s : App.Serve.State)
    (read : Except ExactJSON.ReadError ExactJSON.Value)
    (none : Serve.Calls App.Serve.Method.reader read = []) :
    App.Serve.step s (.received read) =
      (s, (Serve.respondIn App.Serve.Method.reader read []).toList.map Serve.Effect.respond) := by
  sorry

@[kills serve_refuses_unread]
theorem serve_refuses_unread_rejects_dataless :
    ¬∀ (s : App.Serve.State) (read : Except ExactJSON.ReadError ExactJSON.Value),
        Serve.Calls App.Serve.Method.reader read = [] →
          Serve.dataless App.Serve.step s (.received read) =
            (s,
              (Serve.respondIn App.Serve.Method.reader read []).toList.map
                Serve.Effect.respond) := by
  sorry

@[witness serve_refuses_unread]
theorem serve_refuses_unread_applies :
    ∃ (_ : App.Serve.State) (read : Except ExactJSON.ReadError ExactJSON.Value),
      Serve.Calls App.Serve.Method.reader read = [] := by
  sorry

theorem serve_responds (s : App.Serve.State) (read : Except ExactJSON.ReadError ExactJSON.Value)
    (results : Nat → Api.Found × Serve.Shows) (order : List Nat)
    (asks :
      ∀ (id : Serve.Id) (method : String) (request : Api.Request) (input : List UInt8)
        (client : String),
        Serve.Effect.perform (.stream id) method request input client ∉
          (App.Serve.step s (.received read)).2)
    (answering : order.Perm (Serve.tickets (App.Serve.step s (.received read)).2)) :
    ∃ answers : List (Except ExactJSON.RPC.Error ExactJSON.Value),
      answers.length = (Serve.Calls App.Serve.Method.reader read).length ∧
        ((Serve.tickets (App.Serve.step s (.received read)).2).map fun ticket =>
              (.ok (App.Serve.result (results ticket).1 (results ticket).2) :
                Except ExactJSON.RPC.Error ExactJSON.Value)).Sublist
          answers ∧
        Serve.Responses App.Serve.step s read results order =
          (Serve.respondIn App.Serve.Method.reader read answers).toList := by
  sorry

@[kills serve_responds]
theorem serve_responds_rejects_one_by_one :
    ¬∀ (s : App.Serve.State) (read : Except ExactJSON.ReadError ExactJSON.Value)
        (results : Nat → Api.Found × Serve.Shows) (order : List Nat),
        (∀ (id : Serve.Id) (method : String) (request : Api.Request) (input : List UInt8)
            (client : String),
            Serve.Effect.perform (.stream id) method request input client ∉
              (Serve.oneByOne App.Serve.step s (.received read)).2) →
          order.Perm (Serve.tickets (Serve.oneByOne App.Serve.step s (.received read)).2) →
          ∃ answers : List (Except ExactJSON.RPC.Error ExactJSON.Value),
            answers.length = (Serve.Calls App.Serve.Method.reader read).length ∧
              ((Serve.tickets (Serve.oneByOne App.Serve.step s (.received read)).2).map
                    fun ticket =>
                    (.ok (App.Serve.result (results ticket).1 (results ticket).2) :
                      Except ExactJSON.RPC.Error ExactJSON.Value)).Sublist
                answers ∧
              Serve.Responses (Serve.oneByOne App.Serve.step) s read results order =
                (Serve.respondIn App.Serve.Method.reader read answers).toList := by
  sorry

@[witness serve_responds]
theorem serve_responds_applies :
    ∃ (s : App.Serve.State) (read : Except ExactJSON.ReadError ExactJSON.Value) (_ :
      Nat → App.Api.Found × App.Serve.Shows) (order : List Nat) (_ :
      ∀ (id : App.Serve.Id) (method : String) (request : App.Api.Request) (input : List UInt8)
        (client : String),
        App.Serve.Effect.perform (.stream id) method request input client ∉
          (App.Serve.step s (.received read)).2),
      order.Perm (App.Serve.tickets (App.Serve.step s (.received read)).2) := by
  sorry

theorem serve_negotiated (s : App.Serve.State) (ev : Serve.Event) :
    Serve.Negotiated App.Serve.Method.reader App.Serve.State.init App.Serve.State.phase
      App.Serve.State.subscription App.Serve.State.watching App.Serve.step s ev := by
  sorry

@[kills serve_negotiated]
theorem serve_negotiated_rejects_eager :
    ¬∀ (s : App.Serve.State) (ev : Serve.Event),
        Serve.Negotiated App.Serve.Method.reader App.Serve.State.init App.Serve.State.phase
          App.Serve.State.subscription App.Serve.State.watching (Serve.eager App.Serve.step) s
          ev := by
  sorry

@[kills serve_negotiated]
theorem serve_negotiated_rejects_chatty :
    ¬∀ (s : App.Serve.State) (ev : Serve.Event),
        Serve.Negotiated App.Serve.Method.reader App.Serve.State.init App.Serve.State.phase
          App.Serve.State.subscription App.Serve.State.watching (Serve.chatty App.Serve.step) s
          ev := by
  sorry

theorem version_one_source (s : App.Serve.State) (id : Serve.Id) (asked : Serve.Initialize)
    (fresh : s.phase = .fresh) (spoken : asked.protocolVersion ∈ Serve.versions)
    (named : Serve.ClientName asked.clientInfo.name) :
    App.Commands.versionLine =
        "linger " ++ Terminal.Mediation.versionNumber ++ " build " ++
          toString Session.Build.number ++
          " serve " ++
          Serve.protocolVersion ∧
      (App.Serve.step s (.received (.ok (Serve.request id "initialize" asked.json)))).2 =
        [.respond
            (ExactJSON.RPC.response id
              (.ok
                (Serve.welcome asked.protocolVersion Terminal.Mediation.versionNumber
                  Session.Build.number)))] := by
  sorry

@[kills version_one_source]
theorem version_one_source_rejects_hardcoded :
    ¬∀ (s : App.Serve.State) (id : Serve.Id) (asked : Serve.Initialize),
        s.phase = .fresh →
          asked.protocolVersion ∈ Serve.versions →
          Serve.ClientName asked.clientInfo.name →
          "linger " ++ Terminal.Mediation.versionNumber ++ " build " ++ toString (241 : Nat) ++
                " serve " ++
                Serve.protocolVersion =
              "linger " ++ Terminal.Mediation.versionNumber ++ " build " ++
                toString Session.Build.number ++
                " serve " ++
                Serve.protocolVersion ∧
            (App.Serve.step s (.received (.ok (Serve.request id "initialize" asked.json)))).2 =
              [.respond
                  (ExactJSON.RPC.response id
                    (.ok
                      (Serve.welcome asked.protocolVersion Terminal.Mediation.versionNumber
                        Session.Build.number)))] := by
  sorry

@[witness version_one_source]
theorem version_one_source_applies :
    ∃ (s : App.Serve.State) (_ : App.Serve.Id) (_ : App.Serve.Initialize),
      s.phase = App.Serve.Phase.fresh := by
  sorry

theorem serve_performs_as_client (s : App.Serve.State) (ev : Serve.Event) :
    (∀ (asker : Serve.Asker) (method : String) (request : Api.Request) (input : List UInt8)
        (client : String),
        Serve.Effect.perform asker method request input client ∈ (App.Serve.step s ev).2 →
          client = App.Serve.State.client s) ∧
      (App.Serve.State.client (App.Serve.step s ev).1 = App.Serve.State.client s ∨
        ∃ (v : ExactJSON.Value) (id : Serve.Id) (params : ExactJSON.Value) (capabilities :
          Option Serve.NoParams) (clientInfo : Serve.Info) (version : String),
          s.phase = .fresh ∧
            ev = .received (.ok v) ∧
            ExactJSON.RPC.request? v = some (some id, "initialize", params) ∧
            App.Serve.Method.reader.fromValue? (.table #[("initialize", params)]) =
              .ok (.initialize capabilities clientInfo version) ∧
            Serve.ClientName clientInfo.name ∧
            App.Serve.State.client (App.Serve.step s ev).1 = clientInfo.name) ∧
      ∀ (v : ExactJSON.Value) (id : Serve.Id) (params : ExactJSON.Value)
        (capabilities : Option Serve.NoParams) (clientInfo : Serve.Info) (version : String),
        s.phase = .fresh →
          ev = .received (.ok v) →
          ExactJSON.RPC.request? v = some (some id, "initialize", params) →
          App.Serve.Method.reader.fromValue? (.table #[("initialize", params)]) =
            .ok (.initialize capabilities clientInfo version) →
          ¬Serve.ClientName clientInfo.name →
          App.Serve.step s ev =
            (s,
              [.respond
                  (ExactJSON.RPC.response id
                    (.error (ExactJSON.RPC.invalidParams Serve.unclean)))]) := by
  sorry

@[kills serve_performs_as_client]
theorem serve_performs_as_client_rejects_cli :
    ¬∀ (s : App.Serve.State) (ev : Serve.Event),
        (∀ (asker : Serve.Asker) (method : String) (request : Api.Request) (input : List UInt8)
            (client : String),
            Serve.Effect.perform asker method request input client ∈
                (Serve.asCli App.Serve.step s ev).2 →
              client = App.Serve.State.client s) ∧
          (App.Serve.State.client (Serve.asCli App.Serve.step s ev).1 = App.Serve.State.client s ∨
            ∃ (v : ExactJSON.Value) (id : Serve.Id) (params : ExactJSON.Value) (capabilities :
              Option Serve.NoParams) (clientInfo : Serve.Info) (version : String),
              s.phase = .fresh ∧
                ev = .received (.ok v) ∧
                ExactJSON.RPC.request? v = some (some id, "initialize", params) ∧
                App.Serve.Method.reader.fromValue? (.table #[("initialize", params)]) =
                  .ok (.initialize capabilities clientInfo version) ∧
                Serve.ClientName clientInfo.name ∧
                App.Serve.State.client (Serve.asCli App.Serve.step s ev).1 = clientInfo.name) ∧
          ∀ (v : ExactJSON.Value) (id : Serve.Id) (params : ExactJSON.Value)
            (capabilities : Option Serve.NoParams) (clientInfo : Serve.Info) (version : String),
            s.phase = .fresh →
              ev = .received (.ok v) →
              ExactJSON.RPC.request? v = some (some id, "initialize", params) →
              App.Serve.Method.reader.fromValue? (.table #[("initialize", params)]) =
                .ok (.initialize capabilities clientInfo version) →
              ¬Serve.ClientName clientInfo.name →
              Serve.asCli App.Serve.step s ev =
                (s,
                  [.respond
                      (ExactJSON.RPC.response id
                        (.error (ExactJSON.RPC.invalidParams Serve.unclean)))]) := by
  sorry

theorem one_renderer (v : Vt.Vt) (row : Vt.Row)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) :
    ((App.Serve.Screen.render v).lines.map fun line => line.text ++ [0x0A]).flatten =
        Render.screenText v ∧
      (App.Serve.Screen.render v).lines =
        (List.range v.rowCount).map (fun y => App.Serve.Line.of (v.getRow y)) ∧
      (App.Serve.Line.of row).text = Render.rowText row ∧
      Serve.Span.expand (App.Serve.Line.of row).spans = Serve.Line.pens row ∧
      Serve.Span.Compact (App.Serve.Line.of row).spans ∧
      (App.Serve.Screen.render v).cursor =
        { x := v.cursorPos.1, y := v.cursorPos.2, visible := v.getModes.cursorVisible } ∧
      (App.Serve.Screen.render v).title = v.windowTitle.map Render.textChar := by
  sorry

@[kills one_renderer]
theorem one_renderer_rejects_untrimmed :
    ¬∀ (v : Vt.Vt) (row : Vt.Row),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          ((Serve.Screen.untrimmed (fun (v : Vt.Vt) => (List.range v.rowCount).map v.getRow)
                      v).lines.map
                  fun line => line.text ++ [0x0A]).flatten =
              Render.screenText v ∧
            (Serve.Screen.untrimmed (fun (v : Vt.Vt) => (List.range v.rowCount).map v.getRow)
                  v).lines =
              (List.range v.rowCount).map (fun y => App.Serve.Line.of (v.getRow y)) ∧
            (App.Serve.Line.of row).text = Render.rowText row ∧
            Serve.Span.expand (App.Serve.Line.of row).spans = Serve.Line.pens row ∧
            Serve.Span.Compact (App.Serve.Line.of row).spans ∧
            (Serve.Screen.untrimmed (fun (v : Vt.Vt) => (List.range v.rowCount).map v.getRow)
                  v).cursor =
              { x := v.cursorPos.1, y := v.cursorPos.2, visible := v.getModes.cursorVisible } ∧
            (Serve.Screen.untrimmed (fun (v : Vt.Vt) => (List.range v.rowCount).map v.getRow)
                  v).title =
              v.windowTitle.map Render.textChar := by
  sorry

theorem history_log_exact (s : App.Serve.State) (version : String) (id : Serve.Id)
    (pending left : Serve.Log Serve.Line) (screen : Serve.Screen)
    (ready : s.phase = .ready version) :
    Serve.HistoryLog App.Serve.State.watching App.Serve.step App.Serve.result s id pending screen
      left := by
  sorry

@[kills history_log_exact]
theorem history_log_exact_rejects_uncounted :
    ¬∀ (s : App.Serve.State) (version : String) (id : Serve.Id)
        (pending left : Serve.Log Serve.Line) (screen : Serve.Screen),
        s.phase = .ready version →
          Serve.HistoryLog App.Serve.State.watching (Serve.uncounted App.Serve.step)
            App.Serve.result s id pending screen left := by
  sorry

@[witness history_log_exact]
theorem history_log_exact_applies :
    ∃ (s : App.Serve.State) (version : String) (_ : App.Serve.Id) (_ : App.Serve.Log App.Serve.Line)
      (_ : App.Serve.Log App.Serve.Line) (_ : App.Serve.Screen),
      s.phase = App.Serve.Phase.ready version := by
  sorry

theorem serve_attach_exact (s : App.Serve.State) (version : String) (id : Serve.Id)
    (dec : Wire.Decoder) (pending bytes screen : List UInt8) (found : App.Api.Found)
    (said : Serve.Log String) (ready : s.phase = .ready version) :
    Serve.AttachStream App.Serve.State.watching App.Serve.step App.Serve.result App.Api.answer
      Os.Answer.code App.Serve.paint Wire.Decoder.feed s id dec pending bytes screen found
      said := by
  sorry

@[kills serve_attach_exact]
theorem serve_attach_exact_rejects_unpainted :
    ¬∀ (s : App.Serve.State) (version : String) (id : Serve.Id) (dec : Wire.Decoder)
        (pending bytes screen : List UInt8) (found : App.Api.Found) (said : Serve.Log String),
        s.phase = .ready version →
          Serve.AttachStream App.Serve.State.watching
            (Serve.unpainted App.Serve.State.watching App.Serve.step) App.Serve.result
            App.Api.answer Os.Answer.code App.Serve.paint Wire.Decoder.feed s id dec pending bytes
            screen found said := by
  sorry

@[kills serve_attach_exact]
theorem serve_attach_exact_rejects_unframed :
    ¬∀ (s : App.Serve.State) (version : String) (id : Serve.Id) (dec : Wire.Decoder)
        (pending bytes screen : List UInt8) (found : App.Api.Found) (said : Serve.Log String),
        s.phase = .ready version →
          Serve.AttachStream App.Serve.State.watching App.Serve.step App.Serve.result App.Api.answer
            Os.Answer.code Serve.unframed Wire.Decoder.feed s id dec pending bytes screen found
            said := by
  sorry

@[kills serve_attach_exact]
theorem serve_attach_exact_rejects_done_anyway :
    ¬∀ (s : App.Serve.State) (version : String) (id : Serve.Id) (dec : Wire.Decoder)
        (pending bytes screen : List UInt8) (found : App.Api.Found) (said : Serve.Log String),
        s.phase = .ready version →
          Serve.AttachStream App.Serve.State.watching App.Serve.step App.Serve.result
            Serve.doneAnyway Os.Answer.code App.Serve.paint Wire.Decoder.feed s id dec pending bytes
            screen found said := by
  sorry

@[witness serve_attach_exact]
theorem serve_attach_exact_applies :
    ∃ (s : App.Serve.State) (version : String) (_ : App.Serve.Id) (_ : Session.Wire.Decoder) (_ :
      List UInt8) (_ : List UInt8) (_ : List UInt8) (_ : App.Api.Found) (_ : App.Serve.Log String),
      s.phase = App.Serve.Phase.ready version := by
  sorry

theorem remote_rows_exact (host : String) (messages : List ExactJSON.Value) (status : UInt32)
    (records : List Serve.Record) :
    Serve.Remote.Rows App.Serve.Remote.heard App.Serve.Remote.rows Name.accept Os.Answer.code host
      messages status records := by
  sorry

@[kills remote_rows_exact]
theorem remote_rows_exact_rejects_unshaken :
    ¬∀ (host : String) (messages : List ExactJSON.Value) (status : UInt32)
        (records : List Serve.Record),
        Serve.Remote.Rows Serve.Remote.unshaken App.Serve.Remote.rows Name.accept Os.Answer.code
          host messages status records := by
  sorry

theorem remote_exact (request : Api.Request) (name : String) (input : List UInt8)
    (messages : List ExactJSON.Value) (status : UInt32) (answer : Os.Answer) (shows : Serve.Shows)
    (host : String) (t : Remote.Transport) (carry : List String → List UInt8 → Option (List UInt8))
    (delivers : Remote.Transport.Delivers carry t) (bytes : List UInt8) :
    Serve.Remote.Exact App.Serve.Remote.call App.Serve.Method.reader App.Serve.Call.request?
        App.Serve.Remote.heard Os.Answer.code App.Serve.Remote.found App.Api.answer
        App.Serve.Remote.said Remote.scrub request name input messages status answer shows host ∧
      Remote.argv t = t.command ++ ["linger", "serve"] ∧
      (carry (Remote.argv t) bytes = none ∨ carry (Remote.argv t) bytes = some bytes) := by
  sorry

@[kills remote_exact]
theorem remote_exact_rejects_crossed :
    ¬∀ (request : Api.Request) (name : String) (input : List UInt8)
        (messages : List ExactJSON.Value) (status : UInt32) (answer : Os.Answer)
        (shows : Serve.Shows) (host : String) (t : Remote.Transport)
        (carry : List String → List UInt8 → Option (List UInt8)),
        Remote.Transport.Delivers carry t →
          ∀ (bytes : List UInt8),
            Serve.Remote.Exact
                (fun (request : Api.Request) (name : String) (input : List UInt8) =>
                  App.Serve.Remote.call (if request.op = .detach then .kill name else request) name
                    input)
                App.Serve.Method.reader App.Serve.Call.request? App.Serve.Remote.heard
                Os.Answer.code App.Serve.Remote.found App.Api.answer App.Serve.Remote.said
                Remote.scrub request name input messages status answer shows host ∧
              Remote.argv t = t.command ++ ["linger", "serve"] ∧
              (carry (Remote.argv t) bytes = none ∨ carry (Remote.argv t) bytes = some bytes) := by
  sorry

theorem remote_attach_exact (id : Serve.Id) (stream : List (ExactJSON.Value × List UInt8))
    (typed : List UInt8) :
    Serve.Remote.Relays App.Serve.Remote.relay App.Serve.Remote.keys id stream typed := by sorry

@[kills remote_attach_exact]
theorem remote_attach_exact_rejects_undecoded :
    ¬∀ (id : Serve.Id) (stream : List (ExactJSON.Value × List UInt8)) (typed : List UInt8),
        Serve.Remote.Relays Serve.Remote.undecoded App.Serve.Remote.keys id stream typed := by
  sorry

theorem listed_unrecorded (records : Session.Records) (panes : List Import.Resurrect.Pane)
    (pane : Import.Resurrect.Pane) :
    pane ∈ Import.Resurrect.listed records panes ↔
      pane ∈ panes ∧ records.holds pane.name = false := by
  sorry

@[kills listed_unrecorded]
theorem listed_unrecorded_rejects_never :
    ¬∀ (records : Session.Records) (panes : List Import.Resurrect.Pane)
        (pane : Import.Resurrect.Pane),
        pane ∈
            (fun (_ : Session.Records) (_ : List Import.Resurrect.Pane) =>
                ([] : List Import.Resurrect.Pane))
              records panes ↔
          pane ∈ panes ∧ records.holds pane.name = false := by
  sorry

theorem adopt_exclusive (records : Session.Records) (pane : Import.Resurrect.Pane)
    (contents : Option String) :
    Import.Resurrect.adopt records pane contents =
      if records.holds pane.name then none
      else some (Import.Resurrect.checkpoint pane contents) := by
  sorry

@[kills adopt_exclusive]
theorem adopt_exclusive_rejects_overwrite :
    ¬∀ (records : Session.Records) (pane : Import.Resurrect.Pane) (contents : Option String),
        (fun (_ : Session.Records) (pane : Import.Resurrect.Pane) (contents : Option String) =>
              some (Import.Resurrect.checkpoint pane contents))
            records pane contents =
          if records.holds pane.name then none
          else some (Import.Resurrect.checkpoint pane contents) := by
  sorry

theorem dismissal_happened (afterSave : List UInt8 → Option (List UInt8))
    (kept : Record.Kept afterSave) (deadline heldSince : Option Nat) (now : Nat) :
    Record.answer (afterSave (Record.encode Import.Resurrect.dismissal)) = some .dismissed ∧
      Wait.Next.told
          (Wait.decide deadline heldSince now
            (.recorded (Record.answer (afterSave (Record.encode Import.Resurrect.dismissal))))) =
        some .notFound := by
  sorry

@[kills dismissal_happened]
theorem dismissal_happened_rejects_hangup :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          ∀ (deadline heldSince : Option Nat) (now : Nat),
            Record.answer (afterSave (Record.encode (Record.ended (.signaled 1)))) =
                some .dismissed ∧
              Wait.Next.told
                  (Wait.decide deadline heldSince now
                    (.recorded
                      (Record.answer (afterSave (Record.encode (Record.ended (.signaled 1))))))) =
                some .notFound := by
  sorry

theorem names_round_trip (s name : String) :
    (Name.accept s = some name ↔ name = s ∧ Name.Accepted s) ∧
      (Name.Usable name →
        Remote.targetArgs ["--", name] = some (name, []) ∧
          Names.entryName (Names.entryFile name) = some name) ∧
      Name.accept "build · ✓ tests" = some "build · ✓ tests" := by
  sorry

@[kills names_round_trip]
theorem names_round_trip_rejects_keyed :
    ¬∀ (s name : String),
        (Name.keyed s = some name ↔ name = s ∧ Name.Accepted s) ∧
          (Name.Usable name →
            Remote.targetArgs ["--", name] = some (name, []) ∧
              Names.entryName (Names.entryFile name) = some name) ∧
          Name.keyed "build · ✓ tests" = some "build · ✓ tests" := by
  sorry

theorem check_eq_some_iff (s result : String) :
    Name.check s = some result ↔ result = s ∧ Name.Valid s := by sorry

@[kills check_eq_some_iff]
theorem check_eq_some_iff_rejects_any :
    ¬∀ (s result : String), (fun s => some s) s = some result ↔ result = s ∧ Name.Valid s := by
  sorry

theorem checkHosts_ok_iff (hosts result : List String) :
    Remote.checkHosts hosts = .ok result ↔
      result = hosts ∧ hosts.Nodup ∧ ∀ x ∈ hosts, Remote.hostClean x = true := by
  sorry

@[kills checkHosts_ok_iff]
theorem checkHosts_ok_iff_rejects_any :
    ¬∀ (hosts result : List String),
        (fun (hosts : List String) => (.ok hosts : Except String (List String))) hosts =
            .ok result ↔
          result = hosts ∧ hosts.Nodup ∧ ∀ x ∈ hosts, Remote.hostClean x = true := by
  sorry

theorem metadata_dirs (name pid created cmd dir : String) (saved : Option String) :
    ("start_dir", dir) ∈ Start.metadata name pid created cmd dir saved ∧
      ∀ d,
        ("saved_dir", d) ∈ Start.metadata name pid created cmd dir saved ↔
          saved = some d ∧ d ≠ dir := by
  sorry

@[kills metadata_dirs]
theorem metadata_dirs_rejects_silent :
    ¬∀ (name pid created cmd dir : String) (saved : Option String),
        ("start_dir", dir) ∈
            (fun (_ _ _ _ dir : String) (_ : Option String) => [("start_dir", dir)]) name pid
              created cmd dir saved ∧
          ∀ d,
            ("saved_dir", d) ∈
                (fun (_ _ _ _ dir : String) (_ : Option String) => [("start_dir", dir)]) name pid
                  created cmd dir saved ↔
              saved = some d ∧ d ≠ dir := by
  sorry

theorem start_runs (inherited : String → Option String)
    (start :
      String →
        String → Array String → List (String × Option String) → Spawn.Reset → Option Spawn.Started)
    (runs : Spawn.Runs inherited start) (names : List String)
    (named : ∀ key, (inherited key).isSome → key ∈ names) (id notify dir shell : String)
    (argv : List String) {started : Spawn.Started}
    (ok :
      start dir (Start.programOf shell argv).1 (Start.programOf shell argv).2
          (Start.environment id notify names) Start.reset =
        some started) :
    started.argv = argv.headD shell :: argv.drop 1 ∧
      started.dir = dir ∧
      started.env "LINGER_SESSION" = some id ∧
      started.env "TERM" = some "xterm-256color" ∧
      started.env "COLORTERM" = some "truecolor" ∧
      started.env "TERM_PROGRAM" = some "linger" ∧
      started.env "TERM_PROGRAM_VERSION" = some Mediation.versionNumber ∧
      started.env "NOTIFY_SOCKET" = some notify ∧
      ∀ key,
        key ∉
            ["LINGER_SESSION", "TERM", "COLORTERM", "TERM_PROGRAM", "TERM_PROGRAM_VERSION",
              "NOTIFY_SOCKET"] →
          started.env key = if Start.lingers key then none else inherited key := by
  sorry

@[kills start_runs]
theorem start_runs_rejects_passing :
    ¬∀ (inherited : String → Option String)
        (start :
          String →
            String →
            Array String → List (String × Option String) → Spawn.Reset → Option Spawn.Started),
        Spawn.Runs inherited start →
          ∀ (names : List String),
            (∀ key, (inherited key).isSome → key ∈ names) →
              ∀ (id notify dir shell : String) (argv : List String) {started : Spawn.Started},
                start dir (Start.programOf shell argv).1 (Start.programOf shell argv).2
                      ((fun (id notify : String) (_ : List String) =>
                          Start.environment id notify [])
                        id notify names)
                      Start.reset =
                    some started →
                  started.argv = argv.headD shell :: argv.drop 1 ∧
                    started.dir = dir ∧
                    started.env "LINGER_SESSION" = some id ∧
                    started.env "TERM" = some "xterm-256color" ∧
                    started.env "COLORTERM" = some "truecolor" ∧
                    started.env "TERM_PROGRAM" = some "linger" ∧
                    started.env "TERM_PROGRAM_VERSION" = some Mediation.versionNumber ∧
                    started.env "NOTIFY_SOCKET" = some notify ∧
                    ∀ key,
                      key ∉
                          ["LINGER_SESSION", "TERM", "COLORTERM", "TERM_PROGRAM",
                            "TERM_PROGRAM_VERSION", "NOTIFY_SOCKET"] →
                        started.env key = if Start.lingers key then none else inherited key := by
  sorry

@[witness start_runs]
theorem start_runs_applies :
    ∃ (inherited : String → Option String) (start :
      String →
        String →
        Array String →
        List (String × Option String) → Session.Spawn.Reset → Option Session.Spawn.Started)
      (_ : Session.Spawn.Runs inherited start) (names : List String) (_ :
      ∀ (key : String), (inherited key).isSome = true → key ∈ names) (id : String) (notify : String)
      (dir : String) (shell : String) (argv : List String) (started : Session.Spawn.Started),
      start dir (Session.Start.programOf shell argv).fst (Session.Start.programOf shell argv).snd
          (Session.Start.environment id notify names) Session.Start.reset =
        some started := by
  sorry

theorem start_clean
    (start :
      String →
        String → Array String → List (String × Option String) → Spawn.Reset → Option Spawn.Started)
    (clean : Spawn.Clean start) (name notify dir shell : String) (names argv : List String)
    {started : Spawn.Started}
    (ok :
      start dir (Start.programOf shell argv).1 (Start.programOf shell argv).2
          (Start.environment name notify names) Start.reset =
        some started) :
    (∀ sig, started.ignored sig = false) ∧
      (∀ sig, started.blocked sig = false) ∧
      ∀ fd, started.descriptor fd = if fd < 3 then some .terminal else none := by
  sorry

@[kills start_clean]
theorem start_clean_rejects_inherited :
    ¬∀
        (start :
          String →
            String →
            Array String → List (String × Option String) → Spawn.Reset → Option Spawn.Started),
        Spawn.Clean start →
          ∀ (name notify dir shell : String) (names argv : List String) {started : Spawn.Started},
            start dir (Start.programOf shell argv).1 (Start.programOf shell argv).2
                  (Start.environment name notify names)
                  ({ dispositions := false, mask := true, descriptors := true } : Spawn.Reset) =
                some started →
              (∀ sig, started.ignored sig = false) ∧
                (∀ sig, started.blocked sig = false) ∧
                ∀ fd, started.descriptor fd = if fd < 3 then some .terminal else none := by
  sorry

@[witness start_clean]
theorem start_clean_applies :
    ∃ (start :
      String →
        String →
        Array String →
        List (String × Option String) → Session.Spawn.Reset → Option Session.Spawn.Started)
      (_ : Session.Spawn.Clean start) (name : String) (notify : String) (dir : String) (shell :
      String) (names : List String) (argv : List String) (started : Session.Spawn.Started),
      start dir (Session.Start.programOf shell argv).fst (Session.Start.programOf shell argv).snd
          (Session.Start.environment name notify names) Session.Start.reset =
        some started := by
  sorry

theorem ending_protocol (o : Origin Vt.Vt) (pre : List Event) (ev : Event) :
    ((ev.ends true).isSome = true →
        (Session.reach State.boot Handoff.load Session.step o pre).map
              (fun s => (Session.step s ev).2) =
            (Session.reach State.boot Handoff.load Session.step o pre).map
              (fun s => Ending.effects ev s.roster ((Session.step s ev).2.filter Effect.isOutput)) ∧
          (Session.reach State.boot Handoff.load Session.step o (pre ++ [ev])).map State.terminal =
            (Session.reach State.boot Handoff.load Session.step o pre).map State.terminal) ∧
      ((ev.ends true).isNone = true →
        (Session.reach State.boot Handoff.load Session.step o pre).all
              (fun s => (Session.step s ev).2.all (!·.final)) =
            true ∧
          ((∀ e ∈ pre, (e.ends true).isNone) →
            (Session.reach State.boot Handoff.load Session.step o pre).all
                (fun s => (Session.step s ev).2.all (!·.tells)) =
              true)) := by
  sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_recorded :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Session.reach State.boot Handoff.load (Session.recordsAlways Session.step) o pre).map
                  (fun s => (Session.recordsAlways Session.step s ev).2) =
                (Session.reach State.boot Handoff.load (Session.recordsAlways Session.step) o
                      pre).map
                  (fun s =>
                    Ending.effects ev s.roster
                      ((Session.recordsAlways Session.step s ev).2.filter Effect.isOutput)) ∧
              (Session.reach State.boot Handoff.load (Session.recordsAlways Session.step) o
                      (pre ++ [ev])).map
                  State.terminal =
                (Session.reach State.boot Handoff.load (Session.recordsAlways Session.step) o
                      pre).map
                  State.terminal) ∧
          ((ev.ends true).isNone = true →
            (Session.reach State.boot Handoff.load (Session.recordsAlways Session.step) o pre).all
                  (fun s => (Session.recordsAlways Session.step s ev).2.all (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                (Session.reach State.boot Handoff.load (Session.recordsAlways Session.step) o
                        pre).all
                    (fun s => (Session.recordsAlways Session.step s ev).2.all (!·.tells)) =
                  true)) := by
  sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_told :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Session.reach State.boot Handoff.load (Session.tellsAlways Session.step) o pre).map
                  (fun s => (Session.tellsAlways Session.step s ev).2) =
                (Session.reach State.boot Handoff.load (Session.tellsAlways Session.step) o pre).map
                  (fun s =>
                    Ending.effects ev s.roster
                      ((Session.tellsAlways Session.step s ev).2.filter Effect.isOutput)) ∧
              (Session.reach State.boot Handoff.load (Session.tellsAlways Session.step) o
                      (pre ++ [ev])).map
                  State.terminal =
                (Session.reach State.boot Handoff.load (Session.tellsAlways Session.step) o pre).map
                  State.terminal) ∧
          ((ev.ends true).isNone = true →
            (Session.reach State.boot Handoff.load (Session.tellsAlways Session.step) o pre).all
                  (fun s => (Session.tellsAlways Session.step s ev).2.all (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                (Session.reach State.boot Handoff.load (Session.tellsAlways Session.step) o pre).all
                    (fun s => (Session.tellsAlways Session.step s ev).2.all (!·.tells)) =
                  true)) := by
  sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_dropped :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Session.reach State.boot Handoff.load
                      (Session.without Effect.isFinalScreen Session.step) o pre).map
                  (fun s => (Session.without Effect.isFinalScreen Session.step s ev).2) =
                (Session.reach State.boot Handoff.load
                      (Session.without Effect.isFinalScreen Session.step) o pre).map
                  (fun s =>
                    Ending.effects ev s.roster
                      ((Session.without Effect.isFinalScreen Session.step s ev).2.filter
                        Effect.isOutput)) ∧
              (Session.reach State.boot Handoff.load
                      (Session.without Effect.isFinalScreen Session.step) o (pre ++ [ev])).map
                  State.terminal =
                (Session.reach State.boot Handoff.load
                      (Session.without Effect.isFinalScreen Session.step) o pre).map
                  State.terminal) ∧
          ((ev.ends true).isNone = true →
            (Session.reach State.boot Handoff.load
                      (Session.without Effect.isFinalScreen Session.step) o pre).all
                  (fun s =>
                    (Session.without Effect.isFinalScreen Session.step s ev).2.all (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                (Session.reach State.boot Handoff.load
                        (Session.without Effect.isFinalScreen Session.step) o pre).all
                    (fun s =>
                      (Session.without Effect.isFinalScreen Session.step s ev).2.all (!·.tells)) =
                  true)) := by
  sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_unstopped :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Session.reach State.boot Handoff.load (Session.without Effect.stops Session.step) o
                      pre).map
                  (fun s => (Session.without Effect.stops Session.step s ev).2) =
                (Session.reach State.boot Handoff.load (Session.without Effect.stops Session.step) o
                      pre).map
                  (fun s =>
                    Ending.effects ev s.roster
                      ((Session.without Effect.stops Session.step s ev).2.filter Effect.isOutput)) ∧
              (Session.reach State.boot Handoff.load (Session.without Effect.stops Session.step) o
                      (pre ++ [ev])).map
                  State.terminal =
                (Session.reach State.boot Handoff.load (Session.without Effect.stops Session.step) o
                      pre).map
                  State.terminal) ∧
          ((ev.ends true).isNone = true →
            (Session.reach State.boot Handoff.load (Session.without Effect.stops Session.step) o
                      pre).all
                  (fun s => (Session.without Effect.stops Session.step s ev).2.all (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                (Session.reach State.boot Handoff.load (Session.without Effect.stops Session.step) o
                        pre).all
                    (fun s => (Session.without Effect.stops Session.step s ev).2.all (!·.tells)) =
                  true)) := by
  sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_unsaved :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Session.reach State.boot Handoff.load (Session.without Effect.saves Session.step) o
                      pre).map
                  (fun s => (Session.without Effect.saves Session.step s ev).2) =
                (Session.reach State.boot Handoff.load (Session.without Effect.saves Session.step) o
                      pre).map
                  (fun s =>
                    Ending.effects ev s.roster
                      ((Session.without Effect.saves Session.step s ev).2.filter Effect.isOutput)) ∧
              (Session.reach State.boot Handoff.load (Session.without Effect.saves Session.step) o
                      (pre ++ [ev])).map
                  State.terminal =
                (Session.reach State.boot Handoff.load (Session.without Effect.saves Session.step) o
                      pre).map
                  State.terminal) ∧
          ((ev.ends true).isNone = true →
            (Session.reach State.boot Handoff.load (Session.without Effect.saves Session.step) o
                      pre).all
                  (fun s => (Session.without Effect.saves Session.step s ev).2.all (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                (Session.reach State.boot Handoff.load (Session.without Effect.saves Session.step) o
                        pre).all
                    (fun s => (Session.without Effect.saves Session.step s ev).2.all (!·.tells)) =
                  true)) := by
  sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_silent :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Session.reach State.boot Handoff.load (Session.without Effect.tells Session.step) o
                      pre).map
                  (fun s => (Session.without Effect.tells Session.step s ev).2) =
                (Session.reach State.boot Handoff.load (Session.without Effect.tells Session.step) o
                      pre).map
                  (fun s =>
                    Ending.effects ev s.roster
                      ((Session.without Effect.tells Session.step s ev).2.filter Effect.isOutput)) ∧
              (Session.reach State.boot Handoff.load (Session.without Effect.tells Session.step) o
                      (pre ++ [ev])).map
                  State.terminal =
                (Session.reach State.boot Handoff.load (Session.without Effect.tells Session.step) o
                      pre).map
                  State.terminal) ∧
          ((ev.ends true).isNone = true →
            (Session.reach State.boot Handoff.load (Session.without Effect.tells Session.step) o
                      pre).all
                  (fun s => (Session.without Effect.tells Session.step s ev).2.all (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                (Session.reach State.boot Handoff.load (Session.without Effect.tells Session.step) o
                        pre).all
                    (fun s => (Session.without Effect.tells Session.step s ev).2.all (!·.tells)) =
                  true)) := by
  sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_hung_up :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Session.reach State.boot Handoff.load (Session.closesFirst Session.step) o pre).map
                  (fun s => (Session.closesFirst Session.step s ev).2) =
                (Session.reach State.boot Handoff.load (Session.closesFirst Session.step) o pre).map
                  (fun s =>
                    Ending.effects ev s.roster
                      ((Session.closesFirst Session.step s ev).2.filter Effect.isOutput)) ∧
              (Session.reach State.boot Handoff.load (Session.closesFirst Session.step) o
                      (pre ++ [ev])).map
                  State.terminal =
                (Session.reach State.boot Handoff.load (Session.closesFirst Session.step) o pre).map
                  State.terminal) ∧
          ((ev.ends true).isNone = true →
            (Session.reach State.boot Handoff.load (Session.closesFirst Session.step) o pre).all
                  (fun s => (Session.closesFirst Session.step s ev).2.all (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                (Session.reach State.boot Handoff.load (Session.closesFirst Session.step) o pre).all
                    (fun s => (Session.closesFirst Session.step s ev).2.all (!·.tells)) =
                  true)) := by
  sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_unvalidated :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Session.reach State.boot Handoff.decode Session.step o pre).map
                  (fun s => (Session.step s ev).2) =
                (Session.reach State.boot Handoff.decode Session.step o pre).map
                  (fun s =>
                    Ending.effects ev s.roster ((Session.step s ev).2.filter Effect.isOutput)) ∧
              (Session.reach State.boot Handoff.decode Session.step o (pre ++ [ev])).map
                  State.terminal =
                (Session.reach State.boot Handoff.decode Session.step o pre).map State.terminal) ∧
          ((ev.ends true).isNone = true →
            (Session.reach State.boot Handoff.decode Session.step o pre).all
                  (fun s => (Session.step s ev).2.all (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                (Session.reach State.boot Handoff.decode Session.step o pre).all
                    (fun s => (Session.step s ev).2.all (!·.tells)) =
                  true)) := by
  sorry

theorem stops_exactly (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat)
    (chunk : List UInt8) (gone : UInt32 → Nat → Nat → Bool) (ends : Signal.Ends gone)
    (member reaches : Nat → Nat → Bool) (group : Os.Signal.Group member reaches) (program : Nat)
    (alive : List Nat) (members : alive.all (member program) = true) :
    (Session.reach State.boot Handoff.load Session.step o pre).all
          (fun s =>
            !((Session.step s ev).2.any Effect.stops) ||
              ((ev.ends true).isSome || ev.kills Wire.Decoder.feed s.client?)) =
        true ∧
      (Session.reach State.boot Handoff.load Session.step o pre).all
          (fun s =>
            (!((Session.step s ev).2.any Effect.saves) ||
                (ev.isTick || ev.leaves Wire.Decoder.feed s.client? || (ev.ends true).isSome)) &&
              (!((Session.step s ev).2.any Effect.drops) || (ev.ends true).isSome)) =
        true ∧
      (Session.reach State.boot Handoff.load Session.step o pre).all
          (fun s =>
            Kill.heeded Wire.Decoder.feed (s.client? id) id chunk
              (Session.step s (.bytes id chunk)).2) =
        true ∧
      (Session.reach State.boot Handoff.load Session.step o (pre ++ [.bytes id chunk])).map
          State.terminal =
        (Session.reach State.boot Handoff.load Session.step o pre).map
          (fun s =>
            bif (s.client? id).any (Kill.first Wire.Decoder.feed · chunk) then s.terminal
            else (Session.step s (.bytes id chunk)).1.terminal) ∧
      (Session.reach State.boot Handoff.load Session.step o pre).all
          (fun s => (Session.step s (.closed id)).2.all Effect.closeOnly) =
        true ∧
      (Session.reach State.boot Handoff.load Session.step o (pre ++ [.closed id])).map
          State.terminal =
        (Session.reach State.boot Handoff.load Session.step o pre).map State.terminal ∧
      (Session.ending.head?.map (·.signal)) = some 1 ∧
      Session.ending.foldl (Stop.survivors (Stop.reach program reaches) gone) alive = [] := by
  sorry

@[kills stops_exactly]
theorem stops_exactly_rejects_exits :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              ∀ (program : Nat) (alive : List Nat),
                alive.all (member program) = true →
                  (Session.reach State.boot Handoff.load (Session.killExits Session.step) o pre).all
                        (fun s =>
                          !((Session.killExits Session.step s ev).2.any Effect.stops) ||
                            ((ev.ends true).isSome || ev.kills Wire.Decoder.feed s.client?)) =
                      true ∧
                    (Session.reach State.boot Handoff.load (Session.killExits Session.step) o
                            pre).all
                        (fun s =>
                          (!((Session.killExits Session.step s ev).2.any Effect.saves) ||
                              (ev.isTick || ev.leaves Wire.Decoder.feed s.client? ||
                                (ev.ends true).isSome)) &&
                            (!((Session.killExits Session.step s ev).2.any Effect.drops) ||
                              (ev.ends true).isSome)) =
                      true ∧
                    (Session.reach State.boot Handoff.load (Session.killExits Session.step) o
                            pre).all
                        (fun s =>
                          Kill.heeded Wire.Decoder.feed (s.client? id) id chunk
                            (Session.killExits Session.step s (.bytes id chunk)).2) =
                      true ∧
                    (Session.reach State.boot Handoff.load (Session.killExits Session.step) o
                            (pre ++ [.bytes id chunk])).map
                        State.terminal =
                      (Session.reach State.boot Handoff.load (Session.killExits Session.step) o
                            pre).map
                        (fun s =>
                          bif (s.client? id).any (Kill.first Wire.Decoder.feed · chunk) then
                            s.terminal
                          else (Session.killExits Session.step s (.bytes id chunk)).1.terminal) ∧
                    (Session.reach State.boot Handoff.load (Session.killExits Session.step) o
                            pre).all
                        (fun s =>
                          (Session.killExits Session.step s (.closed id)).2.all Effect.closeOnly) =
                      true ∧
                    (Session.reach State.boot Handoff.load (Session.killExits Session.step) o
                            (pre ++ [.closed id])).map
                        State.terminal =
                      (Session.reach State.boot Handoff.load (Session.killExits Session.step) o
                            pre).map
                        State.terminal ∧
                    (Session.ending.head?.map (·.signal)) = some 1 ∧
                    Session.ending.foldl (Stop.survivors (Stop.reach program reaches) gone) alive =
                      [] := by
  sorry

@[kills stops_exactly]
theorem stops_exactly_rejects_closed :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              ∀ (program : Nat) (alive : List Nat),
                alive.all (member program) = true →
                  (Session.reach State.boot Handoff.load (Session.stopsOnClose Session.step) o
                            pre).all
                        (fun s =>
                          !((Session.stopsOnClose Session.step s ev).2.any Effect.stops) ||
                            ((ev.ends true).isSome || ev.kills Wire.Decoder.feed s.client?)) =
                      true ∧
                    (Session.reach State.boot Handoff.load (Session.stopsOnClose Session.step) o
                            pre).all
                        (fun s =>
                          (!((Session.stopsOnClose Session.step s ev).2.any Effect.saves) ||
                              (ev.isTick || ev.leaves Wire.Decoder.feed s.client? ||
                                (ev.ends true).isSome)) &&
                            (!((Session.stopsOnClose Session.step s ev).2.any Effect.drops) ||
                              (ev.ends true).isSome)) =
                      true ∧
                    (Session.reach State.boot Handoff.load (Session.stopsOnClose Session.step) o
                            pre).all
                        (fun s =>
                          Kill.heeded Wire.Decoder.feed (s.client? id) id chunk
                            (Session.stopsOnClose Session.step s (.bytes id chunk)).2) =
                      true ∧
                    (Session.reach State.boot Handoff.load (Session.stopsOnClose Session.step) o
                            (pre ++ [.bytes id chunk])).map
                        State.terminal =
                      (Session.reach State.boot Handoff.load (Session.stopsOnClose Session.step) o
                            pre).map
                        (fun s =>
                          bif (s.client? id).any (Kill.first Wire.Decoder.feed · chunk) then
                            s.terminal
                          else (Session.stopsOnClose Session.step s (.bytes id chunk)).1.terminal) ∧
                    (Session.reach State.boot Handoff.load (Session.stopsOnClose Session.step) o
                            pre).all
                        (fun s =>
                          (Session.stopsOnClose Session.step s (.closed id)).2.all
                            Effect.closeOnly) =
                      true ∧
                    (Session.reach State.boot Handoff.load (Session.stopsOnClose Session.step) o
                            (pre ++ [.closed id])).map
                        State.terminal =
                      (Session.reach State.boot Handoff.load (Session.stopsOnClose Session.step) o
                            pre).map
                        State.terminal ∧
                    (Session.ending.head?.map (·.signal)) = some 1 ∧
                    Session.ending.foldl (Stop.survivors (Stop.reach program reaches) gone) alive =
                      [] := by
  sorry

@[kills stops_exactly]
theorem stops_exactly_rejects_pid :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              ∀ (program : Nat) (alive : List Nat),
                alive.all (member program) = true →
                  (Session.reach State.boot Handoff.load Session.step o pre).all
                        (fun s =>
                          !((Session.step s ev).2.any Effect.stops) ||
                            ((ev.ends true).isSome || ev.kills Wire.Decoder.feed s.client?)) =
                      true ∧
                    (Session.reach State.boot Handoff.load Session.step o pre).all
                        (fun s =>
                          (!((Session.step s ev).2.any Effect.saves) ||
                              (ev.isTick || ev.leaves Wire.Decoder.feed s.client? ||
                                (ev.ends true).isSome)) &&
                            (!((Session.step s ev).2.any Effect.drops) || (ev.ends true).isSome)) =
                      true ∧
                    (Session.reach State.boot Handoff.load Session.step o pre).all
                        (fun s =>
                          Kill.heeded Wire.Decoder.feed (s.client? id) id chunk
                            (Session.step s (.bytes id chunk)).2) =
                      true ∧
                    (Session.reach State.boot Handoff.load Session.step o
                            (pre ++ [.bytes id chunk])).map
                        State.terminal =
                      (Session.reach State.boot Handoff.load Session.step o pre).map
                        (fun s =>
                          bif (s.client? id).any (Kill.first Wire.Decoder.feed · chunk) then
                            s.terminal
                          else (Session.step s (.bytes id chunk)).1.terminal) ∧
                    (Session.reach State.boot Handoff.load Session.step o pre).all
                        (fun s => (Session.step s (.closed id)).2.all Effect.closeOnly) =
                      true ∧
                    (Session.reach State.boot Handoff.load Session.step o (pre ++ [.closed id])).map
                        State.terminal =
                      (Session.reach State.boot Handoff.load Session.step o pre).map
                        State.terminal ∧
                    (Stop.pidOnly.head?.map (·.signal)) = some 1 ∧
                    Stop.pidOnly.foldl (Stop.survivors (Stop.reach program reaches) gone) alive =
                      [] := by
  sorry

theorem visit_result (afterSave : List UInt8 → Option (List UInt8)) (kept : Record.Kept afterSave)
    (readOnly : Bool) (o : Outcome) (n : UInt8) (seen : Option Seen) :
    App.Recovery.visit readOnly (afterSave (Record.encode (.ended o))) =
        [.show, .tell o, .discard] ∧
      App.Recovery.visit readOnly (afterSave (Record.encode (.saved n))) =
        (if readOnly then [.show] else [.resume]) ∧
      App.Recovery.visit readOnly (afterSave (Record.encode (.running seen))) =
        (if readOnly then [.show] else [.resume]) ∧
      App.Recovery.visit readOnly none = (if readOnly then [.show] else [.resume]) := by
  sorry

@[kills visit_result]
theorem visit_result_rejects_resume :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          ∀ (readOnly : Bool) (o : Outcome) (n : UInt8) (seen : Option Seen),
            (fun (readOnly : Bool) (_ : Option (List UInt8)) =>
                    if readOnly then [App.Visit.Step.show] else [App.Visit.Step.resume])
                  readOnly (afterSave (Record.encode (.ended o))) =
                [.show, .tell o, .discard] ∧
              (fun (readOnly : Bool) (_ : Option (List UInt8)) =>
                    if readOnly then [App.Visit.Step.show] else [App.Visit.Step.resume])
                  readOnly (afterSave (Record.encode (.saved n))) =
                (if readOnly then [.show] else [.resume]) ∧
              (fun (readOnly : Bool) (_ : Option (List UInt8)) =>
                    if readOnly then [App.Visit.Step.show] else [App.Visit.Step.resume])
                  readOnly (afterSave (Record.encode (.running seen))) =
                (if readOnly then [.show] else [.resume]) ∧
              (fun (readOnly : Bool) (_ : Option (List UInt8)) =>
                    if readOnly then [App.Visit.Step.show] else [App.Visit.Step.resume])
                  readOnly none =
                (if readOnly then [.show] else [.resume]) := by
  sorry

theorem record_answer (afterSave : List UInt8 → Option (List UInt8))
    (kept : Record.Kept afterSave) : Record.ReadsBack Record.encode Record.answer afterSave := by
  sorry

@[kills record_answer]
theorem record_answer_rejects_unknown :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Record.ReadsBack Record.encode
            (fun (_ : Option (List UInt8)) => some (Ending.program .unknown)) afterSave := by
  sorry

@[kills record_answer]
theorem record_answer_rejects_running :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Record.ReadsBack (fun (_ : Record) => Record.encode (.running none)) Record.answer
            afterSave := by
  sorry

theorem wait_ending (deadline heldSince : Option Nat) (now : Nat) (e : Ending) :
    Wait.decide deadline heldSince now (.ended e) = .answer (.ended e) ∧
      Wait.decide deadline heldSince now (.recorded (some e)) = .answer (.ended e) := by
  sorry

@[kills wait_ending]
theorem wait_ending_rejects_failed :
    ¬∀ (deadline heldSince : Option Nat) (now : Nat) (e : Ending),
        (fun (_ _ : Option Nat) (_ : Nat) (_ : Wait.Heard) => Wait.Next.answer .unknown) deadline
              heldSince now (.ended e) =
            .answer (.ended e) ∧
          (fun (_ _ : Option Nat) (_ : Nat) (_ : Wait.Heard) => Wait.Next.answer .unknown) deadline
              heldSince now (.recorded (some e)) =
            .answer (.ended e) := by
  sorry

theorem wait_held (deadline heldSince : Option Nat) (now : Nat) (heard : Wait.Heard) :
    (Wait.Next.told (Wait.decide deadline heldSince now heard) = some .failed ↔
        heard = .ended (.program .unknown) ∨
          heard = .recorded (some (.program .unknown)) ∨
          heard = .held ∧ ∃ since, heldSince = some since ∧ since + Wait.heldNameMs ≤ now) ∧
      (heard = .held →
        (∀ due, deadline = some due → now < due) →
        (∀ since, heldSince = some since → now < since + Wait.heldNameMs) →
        Wait.decide deadline heldSince now heard = .again (some (heldSince.getD now))) ∧
      (heard = .held →
        ∀ since,
          heldSince = some since →
            now < since + (Session.drainTimeoutMs + (Session.ending.map (·.wait)).sum) →
            Wait.Next.told (Wait.decide deadline heldSince now heard) ≠ some .failed) := by
  sorry

@[kills wait_held]
theorem wait_held_rejects_eager :
    ¬∀ (deadline heldSince : Option Nat) (now : Nat) (heard : Wait.Heard),
        (Wait.Next.told
                ((fun (_ _ : Option Nat) (_ : Nat) (_ : Wait.Heard) => Wait.Next.answer .unknown)
                  deadline heldSince now heard) =
              some .failed ↔
            heard = .ended (.program .unknown) ∨
              heard = .recorded (some (.program .unknown)) ∨
              heard = .held ∧ ∃ since, heldSince = some since ∧ since + Wait.heldNameMs ≤ now) ∧
          (heard = .held →
            (∀ due, deadline = some due → now < due) →
            (∀ since, heldSince = some since → now < since + Wait.heldNameMs) →
            (fun (_ _ : Option Nat) (_ : Nat) (_ : Wait.Heard) => Wait.Next.answer .unknown)
                deadline heldSince now heard =
              .again (some (heldSince.getD now))) ∧
          (heard = .held →
            ∀ since,
              heldSince = some since →
                now < since + (Session.drainTimeoutMs + (Session.ending.map (·.wait)).sum) →
                Wait.Next.told
                    ((fun (_ _ : Option Nat) (_ : Nat) (_ : Wait.Heard) =>
                        Wait.Next.answer .unknown)
                      deadline heldSince now heard) ≠
                  some .failed) := by
  sorry

@[kills wait_held]
theorem wait_held_rejects_drain :
    ¬∀ (deadline heldSince : Option Nat) (now : Nat) (heard : Wait.Heard),
        (Wait.Next.told (Wait.decide deadline heldSince now heard) = some .failed ↔
            heard = .ended (.program .unknown) ∨
              heard = .recorded (some (.program .unknown)) ∨
              heard = .held ∧
                ∃ since, heldSince = some since ∧ since + Session.drainTimeoutMs ≤ now) ∧
          (heard = .held →
            (∀ due, deadline = some due → now < due) →
            (∀ since, heldSince = some since → now < since + Session.drainTimeoutMs) →
            Wait.decide deadline heldSince now heard = .again (some (heldSince.getD now))) ∧
          (heard = .held →
            ∀ since,
              heldSince = some since →
                now < since + (Session.drainTimeoutMs + (Session.ending.map (·.wait)).sum) →
                Wait.Next.told (Wait.decide deadline heldSince now heard) ≠ some .failed) := by
  sorry

theorem kill_answers (taken now : Nat) (heard : Kill.Heard) :
    (Kill.Next.told (Kill.decide taken now heard) = some .done ↔ heard = .free ∨ heard = .newer) ∧
      (Kill.Next.told (Kill.decide taken now heard) = some .notDone ↔
        heard = .asked ∧ taken + Wait.heldNameMs ≤ now) ∧
      (Kill.Next.told (Kill.decide taken now heard) = some .failed ↔
        heard = .held ∧ taken + Wait.heldNameMs ≤ now) ∧
      (Kill.Next.told (Kill.decide taken now heard) = none ↔
        (heard = .asked ∨ heard = .held) ∧ now < taken + Wait.heldNameMs) ∧
      (now < taken + (Session.drainTimeoutMs + (Session.ending.map (·.wait)).sum) →
        Kill.Next.told (Kill.decide taken now heard) = some .done ∨
          Kill.Next.told (Kill.decide taken now heard) = none) := by
  sorry

@[kills kill_answers]
theorem kill_answers_rejects_lock :
    ¬∀ (taken now : Nat) (heard : Kill.Heard),
        (Kill.Next.told (Kill.byLock Wait.heldNameMs taken now heard) = some .done ↔
            heard = .free ∨ heard = .newer) ∧
          (Kill.Next.told (Kill.byLock Wait.heldNameMs taken now heard) = some .notDone ↔
            heard = .asked ∧ taken + Wait.heldNameMs ≤ now) ∧
          (Kill.Next.told (Kill.byLock Wait.heldNameMs taken now heard) = some .failed ↔
            heard = .held ∧ taken + Wait.heldNameMs ≤ now) ∧
          (Kill.Next.told (Kill.byLock Wait.heldNameMs taken now heard) = none ↔
            (heard = .asked ∨ heard = .held) ∧ now < taken + Wait.heldNameMs) ∧
          (now < taken + (Session.drainTimeoutMs + (Session.ending.map (·.wait)).sum) →
            Kill.Next.told (Kill.byLock Wait.heldNameMs taken now heard) = some .done ∨
              Kill.Next.told (Kill.byLock Wait.heldNameMs taken now heard) = none) := by
  sorry

theorem endingFields_injective :
    (∀ o, Session.endingFields (.program o) = Session.outcomeFields o) ∧
      ∀ e₁ e₂, Session.endingFields e₁ = Session.endingFields e₂ → e₁ = e₂ := by
  sorry

@[kills endingFields_injective]
theorem endingFields_injective_rejects_unknown :
    ¬((∀ o,
          (fun (e : Ending) =>
                Session.endingFields (if e = .saved 15 then .program .unknown else e))
              (.program o) =
            Session.outcomeFields o) ∧
        ∀ e₁ e₂,
          (fun (e : Ending) =>
                  Session.endingFields (if e = .saved 15 then .program .unknown else e))
                e₁ =
              (fun (e : Ending) =>
                  Session.endingFields (if e = .saved 15 then .program .unknown else e))
                e₂ →
            e₁ = e₂) := by
  sorry

@[kills endingFields_injective]
theorem endingFields_injective_rejects_silence :
    ¬((∀ o,
          Session.endingFields (.program o) =
            (fun (_ : Outcome) => ([] : List (String × String))) o) ∧
        ∀ e₁ e₂, Session.endingFields e₁ = Session.endingFields e₂ → e₁ = e₂) := by
  sorry

theorem daemon_performs_model {m : Type → Type} [Monad m] [LawfulMonad m] {World : Type}
    (execute : State → World → (eff : Effect Replay.Plan) → m (World × Driver.Reply eff))
    (r : Driver.Result State World) (events : List Event) :
    Driver.run execute r events = Driver.spec Session.step execute r events := by sorry

@[kills daemon_performs_model]
theorem daemon_performs_model_rejects_deaf :
    ¬∀ {m : Type → Type} [Monad m] [LawfulMonad m] {World : Type}
        (execute : State → World → (eff : Effect Replay.Plan) → m (World × Driver.Reply eff))
        (r : Driver.Result State World) (events : List Event),
        Driver.deaf Driver.run execute r events = Driver.spec Session.step execute r events := by
  sorry

@[kills daemon_performs_model]
theorem daemon_performs_model_rejects_restless :
    ¬∀ {m : Type → Type} [Monad m] [LawfulMonad m] {World : Type}
        (execute : State → World → (eff : Effect Replay.Plan) → m (World × Driver.Reply eff))
        (r : Driver.Result State World) (events : List Event),
        Driver.restless Driver.run execute r events =
          Driver.spec Session.step execute r events := by
  sorry

theorem locks_named (records : Session.Records) (name : String)
    (before : ∀ held ∈ records.locks, held = name ∨ records.holds held = true) :
    (Session.Locks.release records name).sockets = records.sockets ∧
      (Session.Locks.release records name).notifies = records.notifies ∧
      (Session.Locks.release records name).checkpoints = records.checkpoints ∧
      (Session.Locks.release records name).endings = records.endings ∧
      (∀ held ∈ records.locks,
        records.holds held = true → held ∈ (Session.Locks.release records name).locks) ∧
      ∀ held ∈ (Session.Locks.release records name).locks,
        (Session.Locks.release records name).holds held = true := by
  sorry

@[kills locks_named]
theorem locks_named_rejects_kept :
    ¬∀ (records : Session.Records) (name : String),
        (∀ held ∈ records.locks, held = name ∨ records.holds held = true) →
          ((fun (records : Session.Records) (_ : String) => records) records name).sockets =
              records.sockets ∧
            ((fun (records : Session.Records) (_ : String) => records) records name).notifies =
              records.notifies ∧
            ((fun (records : Session.Records) (_ : String) => records) records name).checkpoints =
              records.checkpoints ∧
            ((fun (records : Session.Records) (_ : String) => records) records name).endings =
              records.endings ∧
            (∀ held ∈ records.locks,
              records.holds held = true →
                held ∈
                  ((fun (records : Session.Records) (_ : String) => records) records name).locks) ∧
            ∀ held ∈ ((fun (records : Session.Records) (_ : String) => records) records name).locks,
              ((fun (records : Session.Records) (_ : String) => records) records name).holds held =
                true := by
  sorry

theorem bounded :
    App.Bounded State.boot Handoff.load Session.step State.client? State.roster State.fieldList
      State.nextTick Session.pollTimeout Offloop.ask Offloop.done Capture.phases Capture.plan
      Import.Resurrect.captureBytes Import.Resurrect.captureLimit := by
  sorry

@[kills bounded]
theorem bounded_rejects_crowded :
    ¬App.Bounded State.boot Handoff.load Session.step State.client?
        (fun (_ : State) => List.replicate (maxClients + 1) ({ id := 0 } : Client)) State.fieldList
        State.nextTick Session.pollTimeout Offloop.ask Offloop.done Capture.phases Capture.plan
        Import.Resurrect.captureBytes Import.Resurrect.captureLimit := by
  sorry

@[kills bounded]
theorem bounded_rejects_overfull :
    ¬App.Bounded State.boot Handoff.load Session.step State.client? State.roster
        (fun st =>
          if st.terminal.colCount = 80 then [] else List.replicate (maxFields + 1) ("", ""))
        State.nextTick Session.pollTimeout Offloop.ask Offloop.done Capture.phases Capture.plan
        Import.Resurrect.captureBytes Import.Resurrect.captureLimit := by
  sorry

@[kills bounded]
theorem bounded_rejects_oversize :
    ¬App.Bounded State.boot Handoff.load
        (fun (s : State) (_ : Event) =>
          (s,
            ([.send 0 (.output (List.replicate (Wire.maxPayload + 1) 0))] :
              List (Effect Replay.Plan))))
        State.client? State.roster State.fieldList State.nextTick Session.pollTimeout Offloop.ask
        Offloop.done Capture.phases Capture.plan Import.Resurrect.captureBytes
        Import.Resurrect.captureLimit := by
  sorry

@[kills bounded]
theorem bounded_rejects_twice :
    ¬App.Bounded State.boot Handoff.load
        (fun (s : State) (_ : Event) =>
          (s, ([.resizePty 1 1, .resizePty 1 1] : List (Effect Replay.Plan))))
        State.client? State.roster State.fieldList State.nextTick Session.pollTimeout Offloop.ask
        Offloop.done Capture.phases Capture.plan Import.Resurrect.captureBytes
        Import.Resurrect.captureLimit := by
  sorry

@[kills bounded]
theorem bounded_rejects_poll :
    ¬App.Bounded State.boot Handoff.load Session.step State.client? State.roster State.fieldList
        (fun (_ : State) => (some 0 : Option Nat)) Session.pollTimeout Offloop.ask Offloop.done
        Capture.phases Capture.plan Import.Resurrect.captureBytes
        Import.Resurrect.captureLimit := by
  sorry

@[kills bounded]
theorem bounded_rejects_polling :
    ¬App.Bounded State.boot Handoff.load Session.step State.client? State.roster State.fieldList
        State.nextTick (fun (_ : Nat) (_ : List Nat) => (100 : Int32)) Offloop.ask Offloop.done
        Capture.phases Capture.plan Import.Resurrect.captureBytes
        Import.Resurrect.captureLimit := by
  sorry

@[kills bounded]
theorem bounded_rejects_eager :
    ¬App.Bounded State.boot Handoff.load Session.step State.client? State.roster State.fieldList
        State.nextTick Session.pollTimeout Offloop.eager Offloop.done Capture.phases Capture.plan
        Import.Resurrect.captureBytes Import.Resurrect.captureLimit := by
  sorry

@[kills bounded]
theorem bounded_rejects_held :
    ¬App.Bounded State.boot Handoff.load Session.step State.client? State.roster State.fieldList
        State.nextTick Session.pollTimeout Offloop.ask Offloop.done (fun steps => [.locked steps])
        Capture.plan Import.Resurrect.captureBytes Import.Resurrect.captureLimit := by
  sorry

@[kills bounded]
theorem bounded_rejects_inside :
    ¬App.Bounded State.boot Handoff.load Session.step State.client? State.roster State.fieldList
        State.nextTick Session.pollTimeout Offloop.ask Offloop.done Capture.phases
        [.acquire, .load, .render, .write, .release] Import.Resurrect.captureBytes
        Import.Resurrect.captureLimit := by
  sorry

@[kills bounded]
theorem bounded_rejects_unbounded :
    ¬App.Bounded State.boot Handoff.load Session.step State.client? State.roster State.fieldList
        State.nextTick Session.pollTimeout Offloop.ask Offloop.done Capture.phases Capture.plan
        (fun (_ : String) => List.replicate (2 * Import.Resurrect.captureLimit + 1) (0 : UInt8))
        Import.Resurrect.captureLimit := by
  sorry

theorem handoff_carries (s : State) (w : Handoff.World)
    (h :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        (Checkpoint.Decoded Checkpoint.loadBytes) s.terminal)
    (quiet : s.terminal.quiesce = s.terminal) :
    Handoff.decode (Handoff.encode s w) = some (s, w) := by sorry

@[kills handoff_carries]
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
  sorry

@[witness handoff_carries]
theorem handoff_carries_applies :
    ∃ (s : Session.State) (_ : Session.Handoff.World) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        (Session.Checkpoint.Decoded Session.Checkpoint.loadBytes) s.terminal),
      s.terminal.quiesce = s.terminal := by
  sorry

theorem upgrade_keeps (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat)
    (keeps : Os.Exec.Keeps exec) (pid : Nat) (w : Handoff.World) :
    (exec pid [w.childPid] (Handoff.kept w)).1 = pid ∧
      (exec pid [w.childPid] (Handoff.kept w)).2.1 = [w.childPid] ∧
      ∀ fd ∈ w.fds, fd ∈ (exec pid [w.childPid] (Handoff.kept w)).2.2 := by
  sorry

@[kills upgrade_keeps]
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
  sorry

theorem upgrade_probes (bytes : List UInt8) (reported : Option (List Nat)) (taken : Option Bool) :
    Upgrade.takes bytes = (Handoff.load bytes).isSome ∧
      (Upgrade.proceeds reported taken = true ↔
        (∃ formats, reported = some formats ∧ Handoff.version ∈ formats) ∧ taken = some true) := by
  sorry

@[kills upgrade_probes]
theorem upgrade_probes_rejects_unprobed :
    ¬∀ (bytes : List UInt8) (reported : Option (List Nat)) (taken : Option Bool),
        Upgrade.takes bytes = (Handoff.load bytes).isSome ∧
          ((fun (_ : Option (List Nat)) (_ : Option Bool) => true) reported taken = true ↔
            (∃ formats, reported = some formats ∧ Handoff.version ∈ formats) ∧
              taken = some true) := by
  sorry

@[kills upgrade_probes]
theorem upgrade_probes_rejects_unasked :
    ¬∀ (bytes : List UInt8) (reported : Option (List Nat)) (taken : Option Bool),
        Upgrade.takes bytes = (Handoff.load bytes).isSome ∧
          (Upgrade.skipsTake Upgrade.proceeds reported taken = true ↔
            (∃ formats, reported = some formats ∧ Handoff.version ∈ formats) ∧
              taken = some true) := by
  sorry

@[kills upgrade_probes]
theorem upgrade_probes_rejects_credulous :
    ¬∀ (bytes : List UInt8) (reported : Option (List Nat)) (taken : Option Bool),
        Upgrade.takesAll bytes = (Handoff.load bytes).isSome ∧
          (Upgrade.proceeds reported taken = true ↔
            (∃ formats, reported = some formats ∧ Handoff.version ∈ formats) ∧
              taken = some true) := by
  sorry

theorem attach_upgrades (mode : Mode) (b : Nat) (info : List (String × String)) (took : Bool) :
    (Handover.plan mode b info = .handOver ↔
        mode = .writable ∧
          (Handover.Daemon.ofInfo info).hands = true ∧
          (Handover.Daemon.ofInfo info).older b = true) ∧
      (mode = .writable →
        (Handover.Daemon.ofInfo info).hands = true →
        (∃ n,
            Handover.after (Handover.plan mode b info) took (Handover.Daemon.ofInfo info) b =
                some n ∧
              b ≤ n) ∨
          Handover.plan mode b info = .handOver ∧
            took = false ∧
            Handover.after (Handover.plan mode b info) took (Handover.Daemon.ofInfo info) b =
              (Handover.Daemon.ofInfo info).build) := by
  sorry

@[kills attach_upgrades]
theorem attach_upgrades_rejects_kept :
    ¬∀ (mode : Mode) (b : Nat) (info : List (String × String)) (took : Bool),
        ((fun (_ : Mode) (_ : Nat) (_ : List (String × String)) => Handover.Plan.keep) mode b info =
              .handOver ↔
            mode = .writable ∧
              (Handover.Daemon.ofInfo info).hands = true ∧
              (Handover.Daemon.ofInfo info).older b = true) ∧
          (mode = .writable →
            (Handover.Daemon.ofInfo info).hands = true →
            (∃ n,
                Handover.after
                      ((fun (_ : Mode) (_ : Nat) (_ : List (String × String)) => Handover.Plan.keep)
                        mode b info)
                      took (Handover.Daemon.ofInfo info) b =
                    some n ∧
                  b ≤ n) ∨
              (fun (_ : Mode) (_ : Nat) (_ : List (String × String)) => Handover.Plan.keep) mode b
                    info =
                  .handOver ∧
                took = false ∧
                Handover.after
                    ((fun (_ : Mode) (_ : Nat) (_ : List (String × String)) => Handover.Plan.keep)
                      mode b info)
                    took (Handover.Daemon.ofInfo info) b =
                  (Handover.Daemon.ofInfo info).build) := by
  sorry

@[kills attach_upgrades]
theorem attach_upgrades_rejects_equal :
    ¬∀ (mode : Mode) (b : Nat) (info : List (String × String)) (took : Bool),
        (Handover.anyBuild mode b info = .handOver ↔
            mode = .writable ∧
              (Handover.Daemon.ofInfo info).hands = true ∧
              (Handover.Daemon.ofInfo info).older b = true) ∧
          (mode = .writable →
            (Handover.Daemon.ofInfo info).hands = true →
            (∃ n,
                Handover.after (Handover.anyBuild mode b info) took (Handover.Daemon.ofInfo info)
                      b =
                    some n ∧
                  b ≤ n) ∨
              Handover.anyBuild mode b info = .handOver ∧
                took = false ∧
                Handover.after (Handover.anyBuild mode b info) took (Handover.Daemon.ofInfo info)
                    b =
                  (Handover.Daemon.ofInfo info).build) := by
  sorry

@[kills attach_upgrades]
theorem attach_upgrades_rejects_watcher :
    ¬∀ (mode : Mode) (b : Nat) (info : List (String × String)) (took : Bool),
        (Handover.anyMode mode b info = .handOver ↔
            mode = .writable ∧
              (Handover.Daemon.ofInfo info).hands = true ∧
              (Handover.Daemon.ofInfo info).older b = true) ∧
          (mode = .writable →
            (Handover.Daemon.ofInfo info).hands = true →
            (∃ n,
                Handover.after (Handover.anyMode mode b info) took (Handover.Daemon.ofInfo info) b =
                    some n ∧
                  b ≤ n) ∨
              Handover.anyMode mode b info = .handOver ∧
                took = false ∧
                Handover.after (Handover.anyMode mode b info) took (Handover.Daemon.ofInfo info) b =
                  (Handover.Daemon.ofInfo info).build) := by
  sorry

theorem formats_round_trip (afterSave : List UInt8 → Option (List UInt8))
    (kept : Record.Kept afterSave) :
    Session.FormatsRoundTrip Wire.encode Wire.Decoder.feed Wire.inputFrames Wire.admits Wire.named
      State.boot Handoff.load Session.step Session.infoFields Handoff.encode Handoff.decode
      Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
      Vt.Vt.Decodable Record.encode Record.answer afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_silence :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip (fun (_ : Wire.Msg) => ([] : List UInt8)) Wire.Decoder.feed
            Wire.inputFrames Wire.admits Wire.named State.boot Handoff.load Session.step
            Session.infoFields Handoff.encode Handoff.decode Checkpoint.saveBytes
            Checkpoint.loadBytes Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Record.encode Record.answer afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_one :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Wire.encode Wire.Decoder.feed
            (fun (bytes : List UInt8) => [Wire.Msg.input bytes]) Wire.admits Wire.named State.boot
            Handoff.load Session.step Session.infoFields Handoff.encode Handoff.decode
            Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable Record.encode Record.answer afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_any :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Wire.encode Wire.Decoder.feed Wire.inputFrames
            (fun (_ : Option Nat) => true) Wire.named State.boot Handoff.load Session.step
            Session.infoFields Handoff.encode Handoff.decode Checkpoint.saveBytes
            Checkpoint.loadBytes Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Record.encode Record.answer afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_unread :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Wire.encode Wire.Decoder.feed Wire.inputFrames Wire.admits
            (fun (fields : List (String × String)) => fields) State.boot Handoff.load Session.step
            Session.infoFields Handoff.encode Handoff.decode Checkpoint.saveBytes
            Checkpoint.loadBytes Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Record.encode Record.answer afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_dropped :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Wire.encode Wire.Decoder.feed Wire.inputFrames Wire.admits
            (fun (fields : List (String × String)) => fields.filter (·.1 != "protocol")) State.boot
            Handoff.load Session.step Session.infoFields Handoff.encode Handoff.decode
            Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable Record.encode Record.answer afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_empty :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Wire.encode Wire.Decoder.feed Wire.inputFrames Wire.admits
            Wire.named State.boot Handoff.load Session.step
            (fun (_ : State) => ([] : List (String × String))) Handoff.encode Handoff.decode
            Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable Record.encode Record.answer afterSave := by
  sorry

@[kills formats_round_trip]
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
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_refusal :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Wire.encode Wire.Decoder.feed Wire.inputFrames Wire.admits
            Wire.named State.boot Handoff.load Session.step Session.infoFields Handoff.encode
            Handoff.decode Checkpoint.saveBytes
            (fun (_ : ByteArray) => (none : Option (Checkpoint.Ckpt Vt.Vt))) Vt.Vt.init Vt.Vt.feed
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Record.encode Record.answer afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_fixed :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Wire.encode Wire.Decoder.feed Wire.inputFrames Wire.admits
            Wire.named State.boot Handoff.load Session.step Session.infoFields Handoff.encode
            Handoff.decode
            (fun (_ : Checkpoint.Ckpt Vt.Vt) => Checkpoint.saveBytes ⟨Vt.Vt.init 1 1, "x", []⟩)
            Checkpoint.loadBytes Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Record.encode Record.answer afterSave := by
  sorry

@[kills formats_round_trip]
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
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_current :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Wire.encode Wire.Decoder.feed Wire.inputFrames Wire.admits
            Wire.named State.boot Handoff.load Session.step Session.infoFields Handoff.encode
            Handoff.decode Checkpoint.saveBytes
            (fun (b : ByteArray) => Checkpoint.loadBytes (b.set! 4 5)) Vt.Vt.init Vt.Vt.feed
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Record.encode Record.answer afterSave := by
  sorry

theorem resume_restores :
    App.ResumeRestores Recovery.decide Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init
      Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable State.boot Session.bootVt State.terminal
      State.fieldList Import.Resurrect.checkpoint Capture.shows := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_fresh :
    ¬App.ResumeRestores Recovery.decide Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init
        Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable State.boot
        (fun (_ : Option Vt.Vt) => Vt.Vt.init 1 1) State.terminal State.fieldList
        Import.Resurrect.checkpoint Capture.shows := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_missing :
    ¬App.ResumeRestores
        (fun (create : Bool) (file : Option ByteArray) =>
          ((file.bind Checkpoint.loadBytes).map App.Recovery.resume).getD
            (if create then App.Recovery.fresh else .refuse .notFound))
        Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable State.boot Session.bootVt State.terminal State.fieldList
        Import.Resurrect.checkpoint Capture.shows := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_blank :
    ¬App.ResumeRestores Recovery.decide Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init
        Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable State.boot Session.bootVt
        State.terminal State.fieldList
        (fun (_ : Import.Resurrect.Pane) (_ : Option String) =>
          (⟨Vt.Vt.init 1 1, "", []⟩ : Checkpoint.Ckpt Vt.Vt))
        Capture.shows := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_final_first :
    ¬App.ResumeRestores Recovery.decide Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init
        Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable State.boot Session.bootVt
        State.terminal State.fieldList Import.Resurrect.checkpoint
        (fun (saved final : Option ByteArray) => Capture.shows (final.or saved) none) := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_checkpoint_only :
    ¬App.ResumeRestores Recovery.decide Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init
        Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable State.boot Session.bootVt
        State.terminal State.fieldList Import.Resurrect.checkpoint
        (fun (saved _ : Option ByteArray) => Capture.shows saved none) := by
  sorry

theorem writes_clean :
    App.WritesClean Listing.rowText Listing.terminalListing App.Serve.records Alert.notification
      State.boot Handoff.load Session.step Session.infoText Selector.Picker.step
      Selector.Picker.enter Selector.Picker.relist Selector.Picker.frame Selector.Picker.frameRows
      Selector.Picker.update Selector.Picker.enterAnsi Selector.Picker.exitAnsi Terminal.Title.ansi
      Terminal.Title.update Terminal.Render.screenText Terminal.Render.history
      Terminal.Render.leaveAnsi := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_escaped_row :
    ¬App.WritesClean
        (fun (_ : Option Nat) (_ : Listing.Layout) (_ : List (String × String)) => ['\x1b'])
        Listing.terminalListing App.Serve.records Alert.notification State.boot Handoff.load
        Session.step Session.infoText Selector.Picker.step Selector.Picker.enter
        Selector.Picker.relist Selector.Picker.frame Selector.Picker.frameRows
        Selector.Picker.update Selector.Picker.enterAnsi Selector.Picker.exitAnsi
        Terminal.Title.ansi Terminal.Title.update Terminal.Render.screenText Terminal.Render.history
        Terminal.Render.leaveAnsi := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_reset :
    ¬App.WritesClean Listing.rowText
        (fun (_ : Bool) (_ : Option Nat) (_ : List (List (String × String))) =>
          ([0x1B, 0x63] : List UInt8))
        App.Serve.records Alert.notification State.boot Handoff.load Session.step Session.infoText
        Selector.Picker.step Selector.Picker.enter Selector.Picker.relist Selector.Picker.frame
        Selector.Picker.frameRows Selector.Picker.update Selector.Picker.enterAnsi
        Selector.Picker.exitAnsi Terminal.Title.ansi Terminal.Title.update
        Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveAnsi := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_raw :
    ¬App.WritesClean Listing.rowText Listing.terminalListing
        (fun (rows : List (List (String × String))) => rows.map Listing.Record.ofRow)
        Alert.notification State.boot Handoff.load Session.step Session.infoText
        Selector.Picker.step Selector.Picker.enter Selector.Picker.relist Selector.Picker.frame
        Selector.Picker.frameRows Selector.Picker.update Selector.Picker.enterAnsi
        Selector.Picker.exitAnsi Terminal.Title.ansi Terminal.Title.update
        Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveAnsi := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_escaped_info :
    ¬App.WritesClean Listing.rowText Listing.terminalListing App.Serve.records Alert.notification
        State.boot Handoff.load Session.step (fun (_ : State) => ([0x1B] : List UInt8))
        Selector.Picker.step Selector.Picker.enter Selector.Picker.relist Selector.Picker.frame
        Selector.Picker.frameRows Selector.Picker.update Selector.Picker.enterAnsi
        Selector.Picker.exitAnsi Terminal.Title.ansi Terminal.Title.update
        Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveAnsi := by
  sorry

theorem signals_standard :
    App.Signals.Standard Os.Answer.code Start.failureStatus Os.Env.withColor Os.Env.shellOf
      Os.Env.detachEnabled Os.Env.remotesFile Os.Env.resumeDir := by
  sorry

@[kills signals_standard]
theorem signals_standard_rejects_zero :
    ¬App.Signals.Standard (fun (_ : Os.Answer) => (0 : UInt32)) Start.failureStatus Os.Env.withColor
        Os.Env.shellOf Os.Env.detachEnabled Os.Env.remotesFile Os.Env.resumeDir := by
  sorry

@[kills signals_standard]
theorem signals_standard_rejects_lumped :
    ¬App.Signals.Standard Os.Answer.lumped Start.failureStatus Os.Env.withColor Os.Env.shellOf
        Os.Env.detachEnabled Os.Env.remotesFile Os.Env.resumeDir := by
  sorry

@[kills signals_standard]
theorem signals_standard_rejects_alike :
    ¬App.Signals.Standard Os.Answer.code (fun (_ : Spawn.Failure) => (1 : UInt8)) Os.Env.withColor
        Os.Env.shellOf Os.Env.detachEnabled Os.Env.remotesFile Os.Env.resumeDir := by
  sorry

@[kills signals_standard]
theorem signals_standard_rejects_presence :
    ¬App.Signals.Standard Os.Answer.code Start.failureStatus
        (fun (terminal : Bool) (noColor : Option String) (_ : Option String) =>
          terminal && noColor.isNone)
        Os.Env.shellOf Os.Env.detachEnabled Os.Env.remotesFile Os.Env.resumeDir := by
  sorry

@[kills signals_standard]
theorem signals_standard_rejects_fixed :
    ¬App.Signals.Standard Os.Answer.code Start.failureStatus Os.Env.withColor
        (fun (_ : Option String) => "sh") Os.Env.detachEnabled Os.Env.remotesFile
        Os.Env.resumeDir := by
  sorry

@[kills signals_standard]
theorem signals_standard_rejects_never :
    ¬App.Signals.Standard Os.Answer.code Start.failureStatus Os.Env.withColor Os.Env.shellOf
        (fun (_ : Bool) (_ : Option String) => false) Os.Env.remotesFile Os.Env.resumeDir := by
  sorry

@[kills signals_standard]
theorem signals_standard_rejects_shared :
    ¬App.Signals.Standard Os.Answer.code Start.failureStatus Os.Env.withColor Os.Env.shellOf
        Os.Env.detachEnabled (fun (_ : Option String) => some "remotes") Os.Env.resumeDir := by
  sorry

@[kills signals_standard]
theorem signals_standard_rejects_gone :
    ¬App.Signals.Standard Os.Answer.code Start.failureStatus Os.Env.withColor Os.Env.shellOf
        Os.Env.detachEnabled Os.Env.remotesFile
        (fun (_ : Option String) (saved : String) (_ : Bool) => some saved) := by
  sorry

theorem changed_exactly (s : App.Serve.State) (version : String) (id : Serve.Id)
    (told latest : List Serve.Record) (ready : s.phase = .ready version)
    (subscribed : s.subscription = some id) (was : s.told = some told)
    (now : s.latest = some latest) :
    (App.Serve.step s .writable).2 =
        (if Serve.changes told latest = [] ∧ Serve.removed told latest = [] then []
        else
          [.notify "sessions/changed"
              (Serve.update id (Serve.changes told latest) (Serve.removed told latest))]) ∧
      (App.Serve.step s .writable).1.subscription = some id ∧
      (App.Serve.step s .writable).1.told = some latest ∧
      (App.Serve.step s .writable).1.latest = some latest := by
  sorry

@[kills changed_exactly]
theorem changed_exactly_rejects_chatty :
    ¬∀ (s : App.Serve.State) (version : String) (id : Serve.Id) (told latest : List Serve.Record),
        s.phase = .ready version →
          s.subscription = some id →
          s.told = some told →
          s.latest = some latest →
          (Serve.chatty App.Serve.step s .writable).2 =
              (if Serve.changes told latest = [] ∧ Serve.removed told latest = [] then []
              else
                [.notify "sessions/changed"
                    (Serve.update id (Serve.changes told latest) (Serve.removed told latest))]) ∧
            (Serve.chatty App.Serve.step s .writable).1.subscription = some id ∧
            (Serve.chatty App.Serve.step s .writable).1.told = some latest ∧
            (Serve.chatty App.Serve.step s .writable).1.latest = some latest := by
  sorry

@[witness changed_exactly]
theorem changed_exactly_applies :
    ∃ (s : App.Serve.State) (version : String) (id : App.Serve.Id) (told : List App.Serve.Record)
      (latest : List App.Serve.Record) (_ : s.phase = App.Serve.Phase.ready version) (_ :
      s.subscription = some id) (_ : s.told = some told), s.latest = some latest := by
  sorry

theorem screen_table_exact (s : App.Serve.State) (version : String) (id : Serve.Id)
    (told latest screen : Serve.Screen) (left : Serve.Log Serve.Line)
    (ready : s.phase = .ready version) :
    Serve.ScreenTable App.Serve.State.watching App.Serve.step App.Serve.result
      App.Serve.Screen.changes s id told latest screen left := by
  sorry

@[kills screen_table_exact]
theorem screen_table_exact_rejects_every_line :
    ¬∀ (s : App.Serve.State) (version : String) (id : Serve.Id) (told latest screen : Serve.Screen)
        (left : Serve.Log Serve.Line),
        s.phase = .ready version →
          Serve.ScreenTable App.Serve.State.watching App.Serve.step App.Serve.result
            Serve.Screen.everyLine s id told latest screen left := by
  sorry

@[kills screen_table_exact]
theorem screen_table_exact_rejects_first_change :
    ¬∀ (s : App.Serve.State) (version : String) (id : Serve.Id) (told latest screen : Serve.Screen)
        (left : Serve.Log Serve.Line),
        s.phase = .ready version →
          Serve.ScreenTable App.Serve.State.watching App.Serve.step App.Serve.result
            Serve.Screen.firstChange s id told latest screen left := by
  sorry

@[witness screen_table_exact]
theorem screen_table_exact_applies :
    ∃ (s : App.Serve.State) (version : String) (_ : App.Serve.Id) (_ : App.Serve.Screen) (_ :
      App.Serve.Screen) (_ : App.Serve.Screen) (_ : App.Serve.Log App.Serve.Line),
      s.phase = App.Serve.Phase.ready version := by
  sorry

theorem table_one_renderer :
    Serve.Table.OneRenderer
      (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Vt.Vt.rowCount
      Vt.Vt.colCount Vt.Vt.getRow Render.utf8s Render.dropTrailingBlanks Render.rowText
      App.Serve.Screen.render App.Serve.Table.row App.Serve.Table.render
      App.Serve.Table.changes := by
  sorry

@[kills table_one_renderer]
theorem table_one_renderer_rejects_unmarked :
    ¬Serve.Table.OneRenderer
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Vt.Vt.rowCount
        Vt.Vt.colCount Vt.Vt.getRow Render.utf8s Render.dropTrailingBlanks Render.rowText
        App.Serve.Screen.render Serve.Table.unmarked App.Serve.Table.render
        App.Serve.Table.changes := by
  sorry

@[kills table_one_renderer]
theorem table_one_renderer_rejects_spelled_shadow :
    ¬Serve.Table.OneRenderer
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Vt.Vt.rowCount
        Vt.Vt.colCount Vt.Vt.getRow Render.utf8s Render.dropTrailingBlanks Render.rowText
        App.Serve.Screen.render Serve.Table.spelledShadow App.Serve.Table.render
        App.Serve.Table.changes := by
  sorry

theorem table_follows (s : App.Serve.State) (version : String) (ready : s.phase = .ready version) :
    Serve.TableFollows App.Serve.State.watching App.Serve.step App.Serve.result App.Api.answer
      Os.Answer.code App.Serve.Table.changes s := by
  sorry

@[kills table_follows]
theorem table_follows_rejects_every_row :
    ¬∀ (s : App.Serve.State) (version : String),
        s.phase = .ready version →
          Serve.TableFollows App.Serve.State.watching App.Serve.step App.Serve.result App.Api.answer
            Os.Answer.code Serve.Table.everyRow s := by
  sorry

@[kills table_follows]
theorem table_follows_rejects_first_row :
    ¬∀ (s : App.Serve.State) (version : String),
        s.phase = .ready version →
          Serve.TableFollows App.Serve.State.watching App.Serve.step App.Serve.result App.Api.answer
            Os.Answer.code Serve.Table.firstRow s := by
  sorry

@[kills table_follows]
theorem table_follows_rejects_kept_rows :
    ¬∀ (s : App.Serve.State) (version : String),
        s.phase = .ready version →
          Serve.TableFollows App.Serve.State.watching App.Serve.step App.Serve.result App.Api.answer
            Os.Answer.code Serve.Table.keepsRows s := by
  sorry

@[kills table_follows]
theorem table_follows_rejects_gridless :
    ¬∀ (s : App.Serve.State) (version : String),
        s.phase = .ready version →
          Serve.TableFollows App.Serve.State.watching (Serve.Table.gridless App.Serve.step)
            App.Serve.result App.Api.answer Os.Answer.code App.Serve.Table.changes s := by
  sorry

@[witness table_follows]
theorem table_follows_applies :
    ∃ (s : App.Serve.State) (version : String), s.phase = App.Serve.Phase.ready version := by sorry

theorem controls_reach (s : App.Serve.State) (version : String) (ready : s.phase = .ready version) :
    Serve.ControlsReach App.Serve.State.watching App.Serve.step App.Serve.result s := by sorry

@[kills controls_reach]
theorem controls_reach_rejects_unrelayed :
    ¬∀ (s : App.Serve.State) (version : String),
        s.phase = .ready version →
          Serve.ControlsReach App.Serve.State.watching (Serve.unrelayed App.Serve.step)
            App.Serve.result s := by
  sorry

@[kills controls_reach]
theorem controls_reach_rejects_types_always :
    ¬∀ (s : App.Serve.State) (version : String),
        s.phase = .ready version →
          Serve.ControlsReach App.Serve.State.watching (Serve.typesAlways App.Serve.step)
            App.Serve.result s := by
  sorry

@[witness controls_reach]
theorem controls_reach_applies :
    ∃ (s : App.Serve.State) (version : String), s.phase = App.Serve.Phase.ready version := by sorry

theorem table_controls :
    Serve.Table.Peer.Projects App.Serve.Table.Peer.start App.Serve.Table.Peer.State.readOnly
      App.Serve.Table.Peer.State.version App.Serve.Table.Peer.State.ended
      App.Serve.Table.Peer.Control.reader App.Serve.Table.Peer.step := by
  sorry

@[kills table_controls]
theorem table_controls_rejects_frames_first :
    ¬Serve.Table.Peer.Projects (Serve.Table.Peer.framesFirst App.Serve.Table.Peer.start)
        App.Serve.Table.Peer.State.readOnly App.Serve.Table.Peer.State.version
        App.Serve.Table.Peer.State.ended App.Serve.Table.Peer.Control.reader
        App.Serve.Table.Peer.step := by
  sorry

@[kills table_controls]
theorem table_controls_rejects_typist :
    ¬Serve.Table.Peer.Projects App.Serve.Table.Peer.start App.Serve.Table.Peer.State.readOnly
        App.Serve.Table.Peer.State.version App.Serve.Table.Peer.State.ended
        App.Serve.Table.Peer.Control.reader
        (Serve.Table.Peer.typist App.Serve.Table.Peer.step) := by
  sorry

@[kills table_controls]
theorem table_controls_rejects_eager :
    ¬Serve.Table.Peer.Projects App.Serve.Table.Peer.start App.Serve.Table.Peer.State.readOnly
        App.Serve.Table.Peer.State.version App.Serve.Table.Peer.State.ended
        App.Serve.Table.Peer.Control.reader (Serve.Table.Peer.eager App.Serve.Table.Peer.step) := by
  sorry

@[kills table_controls]
theorem table_controls_rejects_late_parser :
    ¬Serve.Table.Peer.Projects App.Serve.Table.Peer.start App.Serve.Table.Peer.State.readOnly
        App.Serve.Table.Peer.State.version App.Serve.Table.Peer.State.ended
        App.Serve.Table.Peer.Control.reader
        (Serve.Table.Peer.lateParser App.Serve.Table.Peer.step) := by
  sorry

theorem start_answer_true (r : Start.Request) (h : Start.Reachable Start.proceeds Start.answer r) :
    (r.answer = some .started → r.runs = true) ∧
      (r.answer = some .notStarted → r.runs = false) := by
  sorry

@[kills start_answer_true]
theorem start_answer_true_rejects_started :
    ¬∀ (r : Start.Request),
        Start.Reachable Start.proceeds (fun _ _ => Start.Answer.started) r →
          (r.answer = some .started → r.runs = true) ∧
            (r.answer = some .notStarted → r.runs = false) := by
  sorry

@[kills start_answer_true]
theorem start_answer_true_rejects_proceed :
    ¬∀ (r : Start.Request),
        Start.Reachable (fun _ => true) Start.answer r →
          (r.answer = some .started → r.runs = true) ∧
            (r.answer = some .notStarted → r.runs = false) := by
  sorry

@[witness start_answer_true]
theorem start_answer_true_applies :
    ∃ (r : Session.Start.Request),
      Session.Start.Reachable Session.Start.proceeds Session.Start.answer r := by
  sorry

theorem crash_costs_last_save (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray)
    (durable : Disk.Durable afterCrash) :
    App.CrashCostsLastSave Recovery.decide Checkpoint.saveBytes Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
      Vt.Vt.quiesce Vt.Vt.Decodable Session.step State.boot State.terminal State.fieldList
      State.nextTick afterCrash := by
  sorry

@[kills crash_costs_last_save]
theorem crash_costs_last_save_rejects_fresh :
    ¬∀ (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray),
        Disk.Durable afterCrash →
          App.CrashCostsLastSave (fun _ _ => .fresh) Checkpoint.saveBytes Vt.Vt.init Vt.Vt.feed
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.step State.boot State.terminal
            State.fieldList State.nextTick afterCrash := by
  sorry

@[kills crash_costs_last_save]
theorem crash_costs_last_save_rejects_unsaved :
    ¬∀ (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray),
        Disk.Durable afterCrash →
          App.CrashCostsLastSave Recovery.decide Checkpoint.saveBytes Vt.Vt.init Vt.Vt.feed
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable (Session.without Effect.saves Session.step)
            State.boot State.terminal State.fieldList State.nextTick afterCrash := by
  sorry

@[kills crash_costs_last_save]
theorem crash_costs_last_save_rejects_never :
    ¬∀ (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray),
        Disk.Durable afterCrash →
          App.CrashCostsLastSave Recovery.decide Checkpoint.saveBytes Vt.Vt.init Vt.Vt.feed
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.step State.boot State.terminal
            State.fieldList (fun _ => none) afterCrash := by
  sorry

theorem fault_contained (f : Fault)
    (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray)
    (durable : Disk.Durable afterCrash) :
    Fault.Contained Recovery.decide Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init Vt.Vt.feed
      Vt.Vt.resize Vt.Vt.quiesce Session.step State.boot State.terminal State.fieldList
      State.nextTick State.roster Buf.Buf.empty Buf.bufOffer Buf.bufEnqueue Buf.bufAdvance
      Buf.owedLen Serve.step Serve.State.phase Serve.State.subscription Serve.State.told
      Serve.State.latest Serve.Log.push Listing.rowStatus Status.classify Capture.phases
      Capture.plan Offloop.ask Offloop.done afterCrash f f.cost := by
  sorry

@[kills fault_contained]
theorem fault_contained_rejects_uncut :
    ¬∀ f afterCrash,
        Disk.Durable afterCrash →
          Fault.Contained Recovery.decide Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Session.step State.boot State.terminal
            State.fieldList State.nextTick State.roster Buf.Buf.empty Buf.bufOffer
            (fun cap b more => ((Buf.bufEnqueue cap b more).1, false)) Buf.bufAdvance Buf.owedLen
            Serve.step Serve.State.phase Serve.State.subscription Serve.State.told
            Serve.State.latest Serve.Log.push Listing.rowStatus Status.classify Capture.phases
            Capture.plan Offloop.ask Offloop.done afterCrash f f.cost := by
  sorry

@[kills fault_contained]
theorem fault_contained_rejects_fresh :
    ¬∀ f afterCrash,
        Disk.Durable afterCrash →
          Fault.Contained (fun _ _ => .fresh) Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Session.step State.boot State.terminal
            State.fieldList State.nextTick State.roster Buf.Buf.empty Buf.bufOffer Buf.bufEnqueue
            Buf.bufAdvance Buf.owedLen Serve.step Serve.State.phase Serve.State.subscription
            Serve.State.told Serve.State.latest Serve.Log.push Listing.rowStatus Status.classify
            Capture.phases Capture.plan Offloop.ask Offloop.done afterCrash f f.cost := by
  sorry

@[kills fault_contained]
theorem fault_contained_rejects_never :
    ¬∀ f afterCrash,
        Disk.Durable afterCrash →
          Fault.Contained Recovery.decide Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Session.step State.boot State.terminal
            State.fieldList (fun _ => none) State.roster Buf.Buf.empty Buf.bufOffer Buf.bufEnqueue
            Buf.bufAdvance Buf.owedLen Serve.step Serve.State.phase Serve.State.subscription
            Serve.State.told Serve.State.latest Serve.Log.push Listing.rowStatus Status.classify
            Capture.phases Capture.plan Offloop.ask Offloop.done afterCrash f f.cost := by
  sorry

@[kills fault_contained]
theorem fault_contained_rejects_exits :
    ¬∀ f afterCrash,
        Disk.Durable afterCrash →
          Fault.Contained Recovery.decide Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce (Fault.exitsOnClose Session.step) State.boot
            State.terminal State.fieldList State.nextTick State.roster Buf.Buf.empty Buf.bufOffer
            Buf.bufEnqueue Buf.bufAdvance Buf.owedLen Serve.step Serve.State.phase
            Serve.State.subscription Serve.State.told Serve.State.latest Serve.Log.push
            Listing.rowStatus Status.classify Capture.phases Capture.plan Offloop.ask Offloop.done
            afterCrash f f.cost := by
  sorry

@[kills fault_contained]
theorem fault_contained_rejects_queued :
    ¬∀ f afterCrash,
        Disk.Durable afterCrash →
          Fault.Contained Recovery.decide Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Session.step State.boot State.terminal
            State.fieldList State.nextTick State.roster Buf.Buf.empty Buf.bufOffer Buf.bufEnqueue
            Buf.bufAdvance Buf.owedLen (Serve.queued Serve.step) Serve.State.phase
            Serve.State.subscription Serve.State.told Serve.State.latest Serve.Log.push
            Listing.rowStatus Status.classify Capture.phases Capture.plan Offloop.ask Offloop.done
            afterCrash f f.cost := by
  sorry

@[kills fault_contained]
theorem fault_contained_rejects_keep_all :
    ¬∀ f afterCrash,
        Disk.Durable afterCrash →
          Fault.Contained Recovery.decide Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Session.step State.boot State.terminal
            State.fieldList State.nextTick State.roster Buf.Buf.empty Buf.bufOffer Buf.bufEnqueue
            Buf.bufAdvance Buf.owedLen Serve.step Serve.State.phase Serve.State.subscription
            Serve.State.told Serve.State.latest Serve.Log.keepAll Listing.rowStatus Status.classify
            Capture.phases Capture.plan Offloop.ask Offloop.done afterCrash f f.cost := by
  sorry

@[kills fault_contained]
theorem fault_contained_rejects_idle :
    ¬∀ f afterCrash,
        Disk.Durable afterCrash →
          Fault.Contained Recovery.decide Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Session.step State.boot State.terminal
            State.fieldList State.nextTick State.roster Buf.Buf.empty Buf.bufOffer Buf.bufEnqueue
            Buf.bufAdvance Buf.owedLen Serve.step Serve.State.phase Serve.State.subscription
            Serve.State.told Serve.State.latest Serve.Log.push (fun _ => ⟨.none, .idle⟩)
            Status.classify Capture.phases Capture.plan Offloop.ask Offloop.done afterCrash f
            f.cost := by
  sorry

@[kills fault_contained]
theorem fault_contained_rejects_inside :
    ¬∀ f afterCrash,
        Disk.Durable afterCrash →
          Fault.Contained Recovery.decide Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Session.step State.boot State.terminal
            State.fieldList State.nextTick State.roster Buf.Buf.empty Buf.bufOffer Buf.bufEnqueue
            Buf.bufAdvance Buf.owedLen Serve.step Serve.State.phase Serve.State.subscription
            Serve.State.told Serve.State.latest Serve.Log.push Listing.rowStatus Status.classify
            Capture.phases [.acquire, .load, .render, .write, .release] Offloop.ask Offloop.done
            afterCrash f f.cost := by
  sorry

@[kills fault_contained]
theorem fault_contained_rejects_held :
    ¬∀ f afterCrash,
        Disk.Durable afterCrash →
          Fault.Contained Recovery.decide Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Session.step State.boot State.terminal
            State.fieldList State.nextTick State.roster Buf.Buf.empty Buf.bufOffer Buf.bufEnqueue
            Buf.bufAdvance Buf.owedLen Serve.step Serve.State.phase Serve.State.subscription
            Serve.State.told Serve.State.latest Serve.Log.push Listing.rowStatus Status.classify
            (fun steps => [.locked steps]) Capture.plan Offloop.ask Offloop.done afterCrash f
            f.cost := by
  sorry

@[kills fault_contained]
theorem fault_contained_rejects_eager :
    ¬∀ f afterCrash,
        Disk.Durable afterCrash →
          Fault.Contained Recovery.decide Checkpoint.saveBytes Checkpoint.loadBytes Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Session.step State.boot State.terminal
            State.fieldList State.nextTick State.roster Buf.Buf.empty Buf.bufOffer Buf.bufEnqueue
            Buf.bufAdvance Buf.owedLen Serve.step Serve.State.phase Serve.State.subscription
            Serve.State.told Serve.State.latest Serve.Log.push Listing.rowStatus Status.classify
            Capture.phases Capture.plan Offloop.eager Offloop.done afterCrash f f.cost := by
  sorry

theorem status_declared :
    App.StatusDeclared Status.classify Status.mark Status.icon Status.legend Status.summary
      Status.attentionName Status.ofAttentionName Status.name Status.ofName Listing.rowStatus := by
  sorry

@[kills status_declared]
theorem status_declared_rejects_idle :
    ¬App.StatusDeclared
        (fun (_ : Status.Obs) => ({ attention := .none, state := .idle } : Status.Status))
        Status.mark Status.icon Status.legend Status.summary Status.attentionName
        Status.ofAttentionName Status.name Status.ofName Listing.rowStatus := by
  sorry

@[kills status_declared]
theorem status_declared_rejects_lumped :
    ¬App.StatusDeclared (Status.lumped Status.classify) Status.mark Status.icon Status.legend
        Status.summary Status.attentionName Status.ofAttentionName Status.name Status.ofName
        Listing.rowStatus := by
  sorry

@[kills status_declared]
theorem status_declared_rejects_single :
    ¬App.StatusDeclared (Status.single Status.classify) Status.mark Status.icon Status.legend
        Status.summary Status.attentionName Status.ofAttentionName Status.name Status.ofName
        Listing.rowStatus := by
  sorry

@[kills status_declared]
theorem status_declared_rejects_unknown_icon :
    ¬App.StatusDeclared Status.classify Status.mark (fun (_ : Status.State) => '?') Status.legend
        Status.summary Status.attentionName Status.ofAttentionName Status.name Status.ofName
        Listing.rowStatus := by
  sorry

@[kills status_declared]
theorem status_declared_rejects_count :
    ¬App.StatusDeclared Status.classify Status.mark Status.icon Status.legend
        (fun (all : List Status.Attention) => toString all.length) Status.attentionName
        Status.ofAttentionName Status.name Status.ofName Listing.rowStatus := by
  sorry

@[kills status_declared]
theorem status_declared_rejects_unknown_rows :
    ¬App.StatusDeclared Status.classify Status.mark Status.icon Status.legend Status.summary
        Status.attentionName Status.ofAttentionName Status.name Status.ofName
        (fun (_ : Listing.Row) => ({ attention := .none, state := .unknown } : Status.Status)) := by
  sorry

theorem views_stable :
    App.ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
      Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
      (fun v : Vt.Vt =>
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
          v.atBoundary = true ∧
          v.getModes.insert = false ∧
          v.getModes.wrap = true ∧
          v.getModes.origin = false ∧
          (Vt.stick v).top = 0 ∧
          (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
      Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
      State.seen Title.compose Alert.announce View.sort View.before := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_resort :
    ¬App.ViewsStable Selector.Picker.step Selector.Picker.enter
        (fun (s : Selector.Picker.State) (_ : Bool) (ordered : List String)
            (descriptions : List (String × String)) =>
          { s with
            candidates := ordered, descriptions := descriptions })
        Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
        State.seen Title.compose Alert.announce View.sort View.before := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_top :
    ¬App.ViewsStable Selector.Picker.step
        (fun (s : Selector.Picker.State) (_ : List String) (_ : Option String)
            (ordered : List String) (descriptions : List (String × String)) =>
          { s with
            candidates := ordered, descriptions := descriptions, cursor := 0 })
        Selector.Picker.relist Selector.Picker.frame Selector.Picker.frameRows
        Selector.Picker.update
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
        State.seen Title.compose Alert.announce View.sort View.before := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_full :
    ¬App.ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.frame Selector.Picker.frameRows
        (fun (_ after : List (List UInt8)) =>
          ([0x1B, 0x5B, 0x48, 0x1B, 0x5B, 0x32, 0x4A] : List UInt8) ++
            (after.intersperse [0x0D, 0x0A]).flatten)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
        State.seen Title.compose Alert.announce View.sort View.before := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_polling :
    ¬App.ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount
        (fun (_ : Bool) (_ : Selector.Picker.Event) => true) Session.step State.seen Title.compose
        Alert.announce View.sort View.before := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_window :
    ¬App.ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
        (Seen.windowed Session.infoFields State.seen) Title.compose Alert.announce View.sort
        View.before := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_first :
    ¬App.ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
        State.seen
        (fun (session application summary : String) (_ : Nat) => summary ++ session ++ application)
        Alert.announce View.sort View.before := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_every_sample :
    ¬App.ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
        State.seen Title.compose Alert.everySample View.sort View.before := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_self :
    ¬App.ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
        State.seen Title.compose Alert.withSelf View.sort View.before := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_arrival :
    ¬App.ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
        State.seen Title.compose Alert.announce View.arrival View.before := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_activity :
    ¬App.ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
        State.seen Title.compose Alert.announce View.byActivity View.before := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_done_above :
    ¬App.ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
        State.seen Title.compose Alert.announce View.doneAboveLive View.before := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_ended_above_saved :
    ¬App.ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
        State.seen Title.compose Alert.announce View.endedAboveSaved View.before := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_none :
    ¬App.ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
        State.seen Title.compose Alert.announce View.sort (fun (_ _ : String) => false) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_lexicographic :
    ¬App.ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
        State.seen Title.compose Alert.announce View.sort
        (fun (a b : String) => decide (a < b)) := by
  sorry

end Linger
