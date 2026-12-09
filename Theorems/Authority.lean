module

public import Linger.App.CoreSpec
public import Linger.App.CoreCode.Serve
public import Linger.Import.CoreCode.Resurrect
public import Linger.Target.CoreCode.Remote
public import Linger.App.CoreCode.Fields
public import Linger.Display.CoreCode.Listing
public import Linger.Display.CoreCode.Status
public import Linger.Display.CoreCode.View
public import Linger.Selector.CoreCode.Picker
public import Linger.Session.CoreCode
public import Linger.Session.CoreCode.Claim
public import Linger.Session.CoreCode.Names
public import Os.WorldSpec
public import Linger.Session.CoreSpec
public import Linger.Session.WorldSpec
public import Linger.Target.CoreCode.Name
public import Linger.Target.CoreSpec
public import Terminal.CoreCode.Mediation
public import Terminal.CoreCode.Render
public import Terminal.CoreCode.Replay
public import Terminal.CoreSpec
import all Linger.App.Proofs.Api
import all Linger.App.Proofs.Capture
import all Linger.App.Proofs.Commands
import all Linger.App.Proofs.Entry
import all Linger.App.Proofs.Kill
import all Linger.App.Proofs.Recovery
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Screen
import all Linger.App.Proofs.Wait
import Linger.Display.Proofs.Clean
import all Linger.App.Proofs.Fields
import all Linger.App.Proofs.Owned
import all Linger.App.Proofs.Owners
import all Linger.Display.Proofs.Alert
import all Linger.Display.Proofs.Listing
import all Linger.Display.Proofs.Status
import all Linger.Display.Proofs.View
import all Linger.Import.Proofs.Resurrect
import all Linger.Selector.Proofs.Picker
import all Linger.Selector.Proofs.Explicit
import all Linger.App.Proofs.Listing
import Linger.Selector.Proofs.Porcelain
import all Linger.App.Proofs.Codec
import ExactJSON.LinesLaws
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
import all Linger.Session.Proofs.Authority
import all Linger.Session.Proofs.Session
import Linger.Session.Proofs.Machine
import all Linger.Session.Proofs.Start
import all Linger.Session.Proofs.Wire
public import Linger.Session.CoreCode.Handoff
public import Linger.Session.CoreCode.Record
public import Linger.Session.CoreCode.Wire
public import Linger.Session.CoreCode.Start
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

/-! # Part 2 of `Challenge.lean`, authority and attribution: the proofs of its headline theorems and their kills

`Challenge.lean` states them; each proof cites the component theorems it restates, and
`Theorems.Solution` gathers every part for `./lake comparator`. -/

public section

namespace Linger

open Linger.Display Linger.Session Linger.Target Terminal

theorem one_owner (grant : Claim.State → Nat → Nat → Bool) (exclusive : Claim.Exclusive grant)
    {s : Claim.State} (reached : Claim.Reachable grant Claim.enters s) {a b resource : Nat}
    {left right : Claim.Lease} (ha : s.active a = some left) (hb : s.active b = some right)
    (leftUses : left.Uses resource) (rightUses : right.Uses resource) : a = b :=
  Claim.at_most_one_owner exclusive reached ha hb leftUses rightUses

theorem one_owner_rejects_socket :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          ∀ {s : Claim.State},
            Claim.Reachable grant (fun (socket _ : Bool) => socket) s →
              ∀ {a b resource : Nat} {left right : Claim.Lease},
                s.active a = some left →
                  s.active b = some right → left.Uses resource → right.Uses resource → a = b := by
  intro h
  -- the operating system grants every free lock, and only a free one
  let grant : Claim.State → Nat → Nat → Bool := fun s _ resource => s.locks resource == none
  have exclusive : Claim.Exclusive grant := fun s _ resource granted => by
    simpa [grant] using granted
  -- process 1 takes socket 1 and acts on lease (1, 3); process 2 takes socket 2 and checkpoint 3
  let s1 : Claim.State := { Claim.initial with locks := Claim.put Claim.initial.locks 1 (some 1) }
  let s2 : Claim.State := { s1 with active := Claim.put s1.active 1 (some ⟨1, 3⟩) }
  let s3 : Claim.State := { s2 with locks := Claim.put s2.locks 2 (some 2) }
  let s4 : Claim.State := { s3 with locks := Claim.put s3.locks 3 (some 2) }
  let s5 : Claim.State := { s4 with active := Claim.put s4.active 2 (some ⟨2, 3⟩) }
  have reached : Claim.Reachable grant (fun (socket _ : Bool) => socket) s5 :=
    ((((Claim.Reachable.initial.next (.acquire _ 1 1 rfl)).next (.enter _ 1 ⟨1, 3⟩ rfl rfl)).next
              (.acquire _ 2 2 rfl)).next
          (.acquire _ 2 3 rfl)).next
      (.enter _ 2 ⟨2, 3⟩ rfl rfl)
  have same := @h grant exclusive s5 reached 1 2 3 ⟨1, 3⟩ ⟨2, 3⟩ rfl rfl (.inr rfl) (.inr rfl)
  exact absurd same (by decide)

theorem names_one_to_one (t : Names.Table) (wf : Names.Wf t) (a b id : String) :
    (Names.resolve t a = some id → Names.resolve t b = some id → a = b) ∧
      (Names.resolve t a = some id ↔ Names.nameOf t id = some a) ∧
      Names.resolve [] a = Name.check a :=
  ⟨Names.resolve_injective wf, Names.resolve_iff_nameOf wf a id, Names.resolve_nil a⟩

theorem names_one_to_one_rejects_stale :
    ¬∀ (t : Names.Table),
        Names.Wf t →
          ∀ (a b id : String),
            (Names.resolveStale t a = some id → Names.resolveStale t b = some id → a = b) ∧
              (Names.resolveStale t a = some id ↔ Names.nameOf t id = some a) ∧
              Names.resolveStale [] a = Name.check a := by
  intro h
  -- `x` renamed `y`: the stale resolution still reaches it by `x`
  have wf : Names.Wf [("y", "x")] := by simp [Names.Wf]
  have := (h [("y", "x")] wf "x" "y" "x").1 (by decide) (by decide)
  exact absurd this (by decide)

theorem rename_moves (t : Names.Table) (wf : Names.Wf t) (old new id : String)
    (found : Names.resolve t old = some id) (free : t.lookup new = none) (other : old ≠ new) :
    Names.Wf (Names.rename t old new id) ∧
      Names.resolve (Names.rename t old new id) new = some id ∧
      Names.resolve (Names.rename t old new id) old ≠ some id ∧
      ∀ n, n ≠ old → n ≠ new → Names.resolve (Names.rename t old new id) n = Names.resolve t n :=
  Names.rename_moves wf found free other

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
  intro h
  have valid : Name.check "a" = some "a" :=
    (Name.check_eq_some_iff "a" "a").mpr
      ⟨rfl, by
        unfold Name.Valid; decide⟩
  have found : Names.resolve [] "a" = some "a" := by rw [Names.resolve_nil, valid]
  have moved := (h [] (by simp [Names.Wf]) "a" "b" "a" found (by decide) (by decide)).2.1
  have : Names.resolve (Names.renameReid [] "a" "b" "a") "b" = some "b" := by
    simp [Names.renameReid, Names.resolve]
  rw [this] at moved
  exact absurd moved (by decide)

theorem claim_fresh (t : Names.Table) (wf : Names.Wf t) (name id : String)
    (unnamed : Names.resolve t name = none) (fresh : Names.Fresh id) (unused : id ∉ t.map (·.2)) :
    Names.Wf (Names.claim t name id) ∧
      Names.resolve (Names.claim t name id) name = some id ∧
      ∀ n, n ≠ name → Names.resolve (Names.claim t name id) n = Names.resolve t n :=
  Names.claim_fresh wf unnamed fresh unused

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
  intro h
  -- `n` renamed `x`, so `n` leads nowhere; a start that took `n` for the ID would share it
  have unnamed : Names.resolve [("x", "n")] "n" = none := by simp [Names.resolve, List.lookup_cons]
  have fresh : Names.Fresh ".a" := ⟨['a'], rfl, by simp, by decide⟩
  have := (h [("x", "n")] (by simp [Names.Wf]) "n" ".a" unnamed fresh (by decide)).2.1
  simp [Names.claimSelf, Names.resolve] at this

theorem nameOf_shown (t : Names.Table) (id name : String) (shown : Names.nameOf t id = some name) :
    (name, id) ∈ t ∨ Name.check id = some name := Names.nameOf_shown t id name shown

theorem nameOf_shown_rejects_bare :
    ¬∀ (t : Names.Table) (id name : String),
        Names.nameOfBare t id = some name → (name, id) ∈ t ∨ Name.check id = some name := by
  intro h
  rcases h [] ".a" ".a" rfl with mem | checked
  · simp at mem
  · have := ((Name.check_eq_some_iff ".a" ".a").mp checked).2
    exact absurd this.2.2.2 (by decide)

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
  rw [Names.rename_plan_eq]
  cases valid <;> cases oldHeld <;> cases older <;> cases newHeld <;> simp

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
  intro h
  cases ((h false true false false).1.mp rfl).1

theorem one_name
    (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat))
    (noReplace : Os.Place.NoReplace placed) (first second : Names.Op) (names : String → Option Nat)
    (src src' dst : String) (file : Nat) (named : names src = some file)
    {after : String → Option Nat}
    (placedFirst : (Names.call first).run placed names src dst = some after) :
    after dst = some file ∧ (Names.call second).run placed after src' dst = none :=
  Names.call_second_fails noReplace first second named placedFirst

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
  intro h
  -- an operating system that places a name only where none is
  let placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat) :=
    fun rename names src dst =>
    if (names dst).isSome ∨ src = dst then none
    else
      some fun p =>
        if p = dst then names src
        else if p = src then (if rename then none else names src) else names p
  have noReplace : Os.Place.NoReplace placed := by
    intro rename names src dst
    refine ⟨fun taken => by simp [placed, taken], fun after placedOk => ?_⟩
    simp only [placed] at placedOk
    split at placedOk
    · cases placedOk
    · rename_i free
      cases placedOk
      have ne : src ≠ dst := fun e => free (Or.inr e)
      refine ⟨ne, by simp, by simp [ne], fun other h1 h2 => by simp [h1, h2]⟩
  have :=
    (@h placed noReplace .create .create (fun p => if p = "s" then some 0 else none) "s" "s" "d" 0
        (by simp)
        (fun p =>
          if p = "d" then (if "s" = "s" then some 0 else none)
          else if p = "s" then none else (if p = "s" then some 0 else none))
        rfl).2
  simp [Names.Call.run] at this

theorem fields_from_owners (reportedFg seenFg : UInt32 → Option Foreground)
    (foreground : Pty.Foreground reportedFg seenFg) (reportedEcho setEcho : UInt32 → Option Bool)
    (echo : Pty.Echo reportedEcho setEcho)
    (received : Nat → List (List UInt8) → List (List UInt8)) (whole : Os.Dgram.Whole received) :
    App.FieldsFromOwners App.Fields.table State.boot Handoff.load Session.step State.fieldList Session.infoFields State.owned State.seen State.terminal State.scanner State.roster State.client? Wire.Decoder.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  App.fields_from_owners_holds foreground echo whole

theorem fields_from_owners_rejects_named_twice :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.Fields.namedTwice State.boot Handoff.load Session.step State.fieldList Session.infoFields State.owned State.seen State.terminal State.scanner State.roster State.client? Wire.Decoder.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- a table that names `status` twice lists one of the keys a listing reads under no row
  intro h
  have := (App.FieldsFromOwners.quiet h).2.1 "status" (by decide)
  revert this
  decide

theorem fields_from_owners_rejects_reset :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.Fields.table State.boot Handoff.load (fun (s : State) (_ : Event) => (State.boot s.terminal [] [], ([] : List (Effect Replay.Plan)))) State.fieldList Session.infoFields State.owned State.seen State.terminal State.scanner State.roster State.client? Wire.Decoder.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- a transition that boots afresh at every event loses the fields the session started with
  intro h
  obtain ⟨-, -, -, -, labelled, -⟩ :=
    Session.boot_observed (Vt.Vt.init 1 1) [("description", "b")] []
  obtain ⟨-, -, -, -, emptied, -⟩ :=
    Session.boot_observed (State.boot (Vt.Vt.init 1 1) [("description", "b")] []).terminal [] []
  have kept :=
    (((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.1 (.boot (Vt.Vt.init 1 1) [("description", "b")] []) []
          (State.boot (Vt.Vt.init 1 1) [("description", "b")] []) rfl).2.2.2.2.2 (.tick 0)).1
  simp only at kept
  rw [emptied, labelled] at kept
  simp [maxFields, recordField] at kept

theorem fields_from_owners_rejects_reboot :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.Fields.table State.boot Handoff.load (fun (_ : State) (_ : Event) => (State.boot (Vt.Vt.init 1 1) [] [], ([] : List (Effect Replay.Plan)))) State.fieldList Session.infoFields State.owned State.seen State.terminal State.scanner State.roster State.client? Wire.Decoder.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- a transition that boots afresh at every event loses the metadata the record began with
  intro h
  obtain ⟨rest, named⟩ := (App.FieldsFromOwners.quiet h).2.2.2.2.2.1 (Vt.Vt.init 1 1) [] [("name", "a")] [.tick 0]
  obtain ⟨tail, counted⟩ := Session.infoFields_metaKv (State.boot (Vt.Vt.init 1 1) [] [])
  have booted :
    (Session.trace
          (fun (_ : State) (_ : Event) =>
            (State.boot (Vt.Vt.init 1 1) [] [], ([] : List (Effect Replay.Plan))))
          (State.boot (Vt.Vt.init 1 1) [] [("name", "a")]) [.tick 0]).1 =
      State.boot (Vt.Vt.init 1 1) [] [] :=
    rfl
  rw [booted, counted, Session.boot_metaKv] at named
  simp at named

theorem fields_from_owners_rejects_rung :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.Fields.table State.boot Handoff.load (fun (s : State) (_ : Event) => Session.step s (.ptyOut [0x07])) State.fieldList Session.infoFields State.owned State.seen State.terminal State.scanner State.roster State.client? Wire.Decoder.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- a session that rings the bell on a client's read asks, with no output and no look
  intro h
  rcases
    (((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.1 (.boot (Vt.Vt.init 80 24) [] []) []
          (State.boot (Vt.Vt.init 80 24) [] []) rfl).2.2.2.2.2 (.bytes 0 [])).2.2.2.2.1 0 [] rfl with
    kept | ⟨-, c, hc, -⟩
  · have := congrArg Owned.asks kept
    simp only at this
    rw [Session.rung_asks] at this
    cases this
  · cases hc

theorem fields_from_owners_rejects_output :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.Fields.table State.boot Handoff.load (Session.outputNotifies Session.step) State.fieldList Session.infoFields State.owned State.seen State.terminal State.scanner State.roster State.client? Wire.Decoder.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- a session that reads its program's output as notifications is ready once it prints `READY=1`
  intro h
  have :=
    ((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.2.1 (Vt.Vt.init 1 1) [] []
        [.ptyOut [0x52, 0x45, 0x41, 0x44, 0x59, 0x3D, 0x31]] [] (by simp) rfl).1
  rw [Session.outputNotifies_ready] at this
  cases this

theorem fields_from_owners_rejects_forgotten :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.Fields.table State.boot Handoff.load (Session.forgetsProgress Session.step) State.fieldList Session.infoFields State.owned State.seen State.terminal State.scanner State.roster State.client? Wire.Decoder.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- an error the program never removed is lost at its next output
  intro h
  have reached :
      Session.reach State.boot Handoff.load (Session.forgetsProgress Session.step)
          (.boot (Vt.Vt.init 2 1) [] []) ([] ++ [.ptyOut (Session.report 0x32)]) =
        some Session.forgotError := by
    rw [Session.reach_snoc, Session.reach_boot, Session.forgotError]
    rfl
  have heard := congrArg Owned.progress
    ((((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.1 (.boot (Vt.Vt.init 2 1) [] []) _
          Session.forgotError reached).2.2.2.2.2 (.ptyOut [])).2.1 [] rfl)
  rw [show ∀ (o : Owned) title asks notice progress marks seen,
      (o.hear title asks notice progress marks seen).progress = progress.getD o.progress from
      fun _ _ _ _ _ _ _ => rfl] at heard
  exact Session.forgets_forgotError heard

theorem fields_from_owners_rejects_unreported :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.Fields.table State.boot Handoff.load Session.step State.fieldList (fun (_ : State) => ([] : List (String × String))) State.owned State.seen State.terminal State.scanner State.roster State.client? Wire.Decoder.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- a report that leaves the foreground out
  intro h
  have shell : Foreground := ⟨1, ["sh"], "/"⟩
  obtain ⟨_, -, missing, -⟩ :=
    ((h (fun _ => some shell) (fun _ => some shell) (fun _ _ found => found) (fun _ => none)
            (fun _ => none) (fun _ _ found => found) (fun _ sent => sent) fun _ _ _ =>
            rfl).2.2.2.2.2.2.1
        (.boot (Vt.Vt.init 1 1) [] []) [] (State.boot (Vt.Vt.init 1 1) [] []) rfl).2.2.2.1 0
      { nowMs := 0, wallS := 0, login := false, foreground := some shell } shell rfl rfl
  simp at missing

theorem fields_from_owners_rejects_counted :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.Fields.table State.boot Handoff.load Session.step State.fieldList (fun (s : State) => [("title", toString s.roster.length)]) State.owned State.seen State.terminal State.scanner State.roster State.client? Wire.Decoder.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- a title read from the clients changes with a connection, which no source of it is
  intro h
  have owned :
    (Session.trace Session.step (State.boot (Vt.Vt.init 1 1) [] []) []).1.owned =
      (Session.trace Session.step (State.boot (Vt.Vt.init 1 1) [] []) [.connected 0]).1.owned :=
    (Session.step_owned_kept _ _ (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ h => by cases h)).symm
  have :=
    (App.FieldsFromOwners.quiet h).2.2.2.2.2.2.2.2 (Vt.Vt.init 1 1) (Vt.Vt.init 1 1) [] [] [] [] [.connected 0]
      (by simp) owned
  revert this
  simp [Session.trace, Session.step, State.roster, State.boot, App.Fields.owns, App.Fields.table,
    Session.maxClients]

theorem fields_from_owners_rejects_window :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.Fields.table State.boot Handoff.load Session.step State.fieldList Session.infoFields State.owned (Seen.windowed Session.infoFields State.seen) State.terminal State.scanner State.roster State.client? Wire.Decoder.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- a program that wrote a moment ago, and declared nothing, reads working by the window
  intro h
  have reached :
      Session.reach State.boot Handoff.load Session.step (.boot (Vt.Vt.init 2 1) [] [])
          ([.ptyOut [], .observed Session.atZero] ++ [.tick 0]) =
        some (Session.step Session.wroteUnticked (.tick 0)).1 := by
    rw [Session.reach_snoc]
    rfl
  have := ((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.1 _ _ _ reached).2.1
  rw [Session.windowed_ticked, Session.ticked_declares_nothing] at this
  cases this

theorem fields_from_owners_rejects_error_working :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.Fields.table State.boot Handoff.load Session.step State.fieldList Session.infoFields State.owned (Seen.errorWorks State.seen) State.terminal State.scanner State.roster State.client? Wire.Decoder.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- an error read as progress under way is not the error the program declared
  intro h
  exact Session.errorWorks_declaredError
    ((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.1 (.boot (Vt.Vt.init 2 1) [] [])
        [.ptyOut (Session.report 0x32)] Session.declaredError rfl).1

theorem fields_from_owners_rejects_pause_working :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.Fields.table State.boot Handoff.load Session.step State.fieldList Session.infoFields State.owned (Seen.pauseWorks State.seen) State.terminal State.scanner State.roster State.client? Wire.Decoder.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- a pause read as progress under way is not the pause the program declared
  intro h
  exact Session.pauseWorks_declaredPause
    ((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.1 (.boot (Vt.Vt.init 2 1) [] [])
        [.ptyOut (Session.report 0x34)] Session.declaredPause rfl).1

theorem fields_from_owners_rejects_any_output :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.Fields.table State.boot Handoff.load Session.step State.fieldList Session.infoFields State.owned (Seen.anyOutput Session.infoFields State.seen) State.terminal State.scanner State.roster State.client? Wire.Decoder.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- output that adds no line to the history, here none at all, is unseen by any output
  intro h
  have :=
    (((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.1 (.boot (Vt.Vt.init 2 1) [] []) []
          (State.boot (Vt.Vt.init 2 1) [] []) rfl).2.2.2.2.2 (.ptyOut [])).2.2.2.2.2.2.2.1 [] rfl
  rw [Session.anyOutput_output, Session.anyOutput_boot, Session.feed_nil_lines] at this
  simp at this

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
  obtain ⟨reported, kept⟩ :=
    Session.trace_started vt (Start.started starter) (Start.metadata name pid created cmd dir saved)
      evs (Start.metadata_unstarted name pid created cmd dir saved)
  rw [Start.started_fields] at reported kept
  obtain ⟨resumed, -⟩ :=
    Session.trace_started vt' [("started_by", starter)]
      (Start.metadata name pid' created' cmd dir saved') evs'
      (Start.metadata_unstarted name pid' created' cmd dir saved')
  refine
    ⟨by
      rw [reported]; simp, ?_⟩
  rw [kept, resumed]
  simp [recordField, maxFields]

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
  intro h
  -- a client's bytes, as an attach sends, would make the session's starter `attach`
  have k :=
    (h (Vt.Vt.init 1 1) (Vt.Vt.init 1 1) "cli" "a" "1" "0" "sh" "/" "1" "0" none none [.bytes 0 []]
        []).1
  simp only [Session.trace, Session.rewritten, List.append_nil] at k
  rw [Session.infoFields_started] at k
  simp [State.boot, Start.started, recordField, maxFields] at k

theorem start_plan (live saved : Bool) :
    (Start.plan live saved = .take ↔ live = false ∧ saved = false) ∧
      (Start.plan live saved = .running ↔ live = true) ∧
      (Start.plan live saved = .saved ↔ live = false ∧ saved = true) := by
  rw [Start.plan_eq]
  cases live <;> cases saved <;> decide

theorem start_plan_rejects_take :
    ¬∀ (live saved : Bool),
        ((fun (_ _ : Bool) => Start.Plan.take) live saved = .take ↔ live = false ∧ saved = false) ∧
          ((fun (_ _ : Bool) => Start.Plan.take) live saved = .running ↔ live = true) ∧
          ((fun (_ _ : Bool) => Start.Plan.take) live saved = .saved ↔
            live = false ∧ saved = true) := by
  intro h
  cases ((h true false).1.mp rfl).1

theorem start_one_owner (live saved : Bool) (fails : Option Spawn.Failure) :
    (Start.result live saved fails = .started ↔ live = false ∧ saved = false ∧ fails = none) ∧
      (∀ plan,
        Start.result live saved fails = .held plan ↔ Start.plan live saved = plan ∧ plan ≠ .take) ∧
      ∀ why,
        Start.result live saved fails = .failed why ↔
          live = false ∧ saved = false ∧ fails = some why :=
  Session.Start.start_one_owner live saved fails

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
  intro h
  -- the wrong start takes the name a saved session holds
  have taken :=
    (h false true none).1.mp
      ((Session.Start.start_one_owner false false none).1.mpr ⟨rfl, rfl, rfl⟩)
  cases taken.2.1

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
            else (Session.step s (.bytes id chunk)).1.terminal) :=
  Session.writers_only_holds Handoff.load (fun _ _ _ loaded => (Handoff.load_valid loaded).2.2.2.1)
    o pre ev id chunk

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
  -- a connection the session holds no record of sends `A`: the wrong step shows it
  intro h
  have shown :=
    congrArg (Option.map Vt.Vt.cursorPos)
      (h (.boot (Vt.Vt.init 10 1) [] []) [] (.connected 0) 0 [0x41]).2
  revert shown
  decide +kernel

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
  -- a connection the session holds no record of sends a resize: the wrong step applies it
  intro h
  exact
    absurd (h (.boot (Vt.Vt.init 1 1) [] []) [] (.connected 0) 0 (Wire.encode (.resize 5 5))).1
      (by decide +kernel)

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
  -- a writer attaches at 20×5 to a session at 1×1: the wrong step asks the pty for no size
  intro h
  exact
    absurd
      (h (.boot (Vt.Vt.init 1 1) [] []) [.connected 1]
          (.bytes 1 (Wire.encode (.attach .writable 20 5))) 2 []).1
      (by decide +kernel)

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
  -- a writer attached from a terminal with no size types: the wrong lookup reads it as a watcher,
  -- whose input the session still writes to the program
  intro h
  exact
    absurd
      (h (.boot (Vt.Vt.init 1 1) [] [])
          [.connected 1, .bytes 1 (Wire.encode (.attach .writable 0 0))] (.connected 2) 1
          (Wire.encode (.input [0x41]))).1
      (by decide +kernel)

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
  -- a connection sends a message this version does not know: the wrong step does not refuse it
  intro h
  exact
    absurd
      (h (.boot (Vt.Vt.init 1 1) [] []) [.connected 1] (.connected 2) 1
          (Wire.encode (.unknown 200 []))).1
      (by decide +kernel)

theorem input_unrecorded (o : Origin Vt.Vt) (evs evs' : List Event)
    (framed : ∀ ev ∈ evs, Framed Wire.encode ev) (typed : Typed Wire.encode evs evs') :
    Session.reach State.boot Handoff.load Session.step o evs =
        Session.reach State.boot Handoff.load Session.step o evs' ∧
      (o.start State.boot Handoff.load).map
          (fun s => (Session.trace Session.step s evs).2.map Effect.blind) =
        (o.start State.boot Handoff.load).map
          (fun s => (Session.trace Session.step s evs').2.map Effect.blind) :=
  Session.input_unrecorded_holds Handoff.load (fun _ _ _ => Session.load_whole) o evs evs' framed
    typed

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
  -- a session that keeps what a client typed in its terminal tells two typings apart
  intro h
  have fits : ∀ bytes : List UInt8, bytes.length ≤ 2 → ∀ m ∈ [Wire.Msg.input bytes], m.Fits := by
    intro bytes hb m hm
    simp only [List.mem_singleton] at hm
    subst hm
    simp only [Wire.Msg.Fits]
    exact Nat.le_trans hb (by decide)
  have typed :
    Typed Wire.encode [.connected 0, .bytes 0 ([Wire.Msg.input [0x41]].flatMap Wire.encode)]
      [.connected 0, .bytes 0 ([Wire.Msg.input [0x41, 0x41]].flatMap Wire.encode)] :=
    .same _ (.input 0 _ _ (fits [0x41] (by decide)) (fits [0x41, 0x41] (by decide)) rfl .nil)
  have framed :
    ∀ ev ∈ [Event.connected 0, .bytes 0 ([Wire.Msg.input [0x41]].flatMap Wire.encode)],
      Framed Wire.encode ev := by
    intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · trivial
    · exact ⟨_, rfl, fits [0x41] (by decide)⟩
  have same := (h (.boot (Vt.Vt.init 10 1) [] []) _ _ framed typed).1
  simp only [Session.reach_boot, Option.some.injEq] at same
  have shown := congrArg (fun s => s.terminal.cursorPos) same
  rw [Session.keepsInput_terminal _ (by decide), Session.keepsInput_terminal _ (by decide)] at shown
  revert shown
  decide +kernel

theorem render_table_head (members : List (String × ExactJSON.Value)) :
    (ExactJSON.Value.render (.table members.toArray)).toList.head? = some '{' := by
  rw [show members.toArray = (⟨members⟩ : Array (String × ExactJSON.Value)) from rfl,
    ExactJSON.Value.text_table]
  rfl

theorem listing_exact :
    App.ListingExact Listing.rowFields Listing.rowText Listing.caption Listing.program Status.mark
      Status.icon Status.ofAttentionName Status.ofName Terminal.Render.textChar
      Terminal.Vt.charWidth Listing.columns Listing.cells App.Serve.records Listing.porcelain
      ExactJSON.encodeLines Selector.Picker.parseSnapshot Selector.Picker.Snapshot.row
      Remote.targetValid Import.Resurrect.dismiss Import.Resurrect.listed
      Status.classify := App.listing_exact_holds

theorem listing_exact_rejects_reply :
    ¬App.ListingExact (fun (_ : String) (info : List (String × String)) => info) Listing.rowText
        Listing.caption Listing.program Status.mark Status.icon Status.ofAttentionName Status.ofName
        Terminal.Render.textChar Terminal.Vt.charWidth Listing.columns Listing.cells
        App.Serve.records Listing.porcelain ExactJSON.encodeLines Selector.Picker.parseSnapshot
        Selector.Picker.Snapshot.row Remote.targetValid Import.Resurrect.dismiss
        Import.Resurrect.listed Status.classify := fun h =>
  absurd (h.1 "s" []) (by simp)

theorem listing_exact_rejects_every_field :
    ¬App.ListingExact Listing.rowFields
        (fun (_ : Option Nat) (_ : Listing.Layout) (info : List (String × String)) =>
          info.flatMap fun kv => kv.2.toList)
        Listing.caption Listing.program Status.mark Status.icon Status.ofAttentionName Status.ofName
        Terminal.Render.textChar Terminal.Vt.charWidth Listing.columns Listing.cells
        App.Serve.records Listing.porcelain ExactJSON.encodeLines Selector.Picker.parseSnapshot
        Selector.Picker.Snapshot.row Remote.targetValid Import.Resurrect.dismiss
        Import.Resurrect.listed Status.classify := by
  intro h
  have :=
    h.2.1 none {} [("label.k", "a")] [("label.k", "b")] (by simp [Listing.sources, List.lookup])
  simp at this

theorem listing_exact_rejects_described :
    ¬App.ListingExact Listing.rowFields Listing.rowText
        (fun (info : List (String × String)) => (info.lookup "description").getD "") Listing.program
        Status.mark Status.icon Status.ofAttentionName Status.ofName Terminal.Render.textChar
        Terminal.Vt.charWidth Listing.columns Listing.cells App.Serve.records Listing.porcelain
        ExactJSON.encodeLines Selector.Picker.parseSnapshot Selector.Picker.Snapshot.row
        Remote.targetValid Import.Resurrect.dismiss Import.Resurrect.listed Status.classify := by
  intro h
  have := (h.2.2.1 [("description", "d"), ("title", "t")]).1 (by simp [List.lookup])
  simp [List.lookup] at this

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
  intro h
  have := (h.2.2.2.1 (some 0) {} []).2 0 rfl
  exact absurd this (by decide)

theorem listing_exact_rejects_join :
    ¬App.ListingExact Listing.rowFields Listing.rowText Listing.caption Listing.program Status.mark
        Status.icon Status.ofAttentionName Status.ofName Terminal.Render.textChar
        Terminal.Vt.charWidth
        (fun (_ : Listing.Layout) (info : List (String × String)) =>
          [(String.intercalate " " (info.map (·.2))).toList])
        Listing.cells App.Serve.records Listing.porcelain ExactJSON.encodeLines
        Selector.Picker.parseSnapshot Selector.Picker.Snapshot.row Remote.targetValid
        Import.Resurrect.dismiss Import.Resurrect.listed Status.classify := by
  intro h
  have := (h.2.2.2.2.1 {} []).2 (by decide)
  simp [Listing.Layout.spans] at this

theorem listing_exact_rejects_all :
    ¬App.ListingExact Listing.rowFields Listing.rowText Listing.caption Listing.program Status.mark
        Status.icon Status.ofAttentionName Status.ofName Terminal.Render.textChar
        Terminal.Vt.charWidth Listing.columns
        (fun (info : List (String × String)) => [String.join (info.map (·.2))]) App.Serve.records
        Listing.porcelain ExactJSON.encodeLines Selector.Picker.parseSnapshot
        Selector.Picker.Snapshot.row Remote.targetValid Import.Resurrect.dismiss
        Import.Resurrect.listed Status.classify := by
  intro h
  have := h.2.2.2.2.2.1 0 [("x", "a")] [] (by decide)
  simp at this

theorem listing_exact_rejects_tsv :
    ¬App.ListingExact Listing.rowFields Listing.rowText Listing.caption Listing.program Status.mark
        Status.icon Status.ofAttentionName Status.ofName Terminal.Render.textChar
        Terminal.Vt.charWidth Listing.columns Listing.cells App.Serve.records Listing.tsv
        ExactJSON.encodeLines Selector.Picker.parseSnapshot Selector.Picker.Snapshot.row
        Remote.targetValid Import.Resurrect.dismiss Import.Resurrect.listed Status.classify := by
  intro h
  -- a session `a`'s porcelain opens with `{`, where the tab-separated block opens with `name`
  have same :=
    congrArg (fun text : String => text.toList.head?) (h.2.2.2.2.2.2.1 [[("name", "a")]]).2
  have opens :
    (ExactJSON.Value.render
          (ExactJSON.toValue
            (Listing.Record.ofRow
              [("name".map Terminal.Render.textChar,
                  "a".map Terminal.Render.textChar)]))).toList.head? =
      some '{' := by
    rw [App.Serve.toValue_record, App.Serve.Record.json]
    exact render_table_head _
  have lines :
    ((App.Serve.records [[("name", "a")]]).toArray.map ExactJSON.toValue).toList =
      [ExactJSON.toValue
          (Listing.Record.ofRow
            [("name".map Terminal.Render.textChar, "a".map Terminal.Render.textChar)])] := by
    simp only [Array.toList_map]
    rfl
  rw [ExactJSON.encodeLines_eq, ExactJSON.renderLines_eq, lines] at same
  simp only [List.map_cons, List.map_nil, String.join_cons, String.join_nil, String.append_empty,
    String.toList_append, List.head?_append, opens, Option.some_or] at same
  simp [Listing.tsv] at same

theorem listing_exact_rejects_own :
    ¬App.ListingExact Listing.rowFields Listing.rowText Listing.caption Listing.program Status.mark
        Status.icon Status.ofAttentionName Status.ofName Terminal.Render.textChar
        Terminal.Vt.charWidth Listing.columns Listing.cells App.Serve.records Listing.porcelain
        ExactJSON.encodeLines Selector.Picker.ownList Selector.Picker.Snapshot.row
        Remote.targetValid Import.Resurrect.dismiss Import.Resurrect.listed Status.classify := by
  intro h
  -- a chooser that read a list of its own would show a session `mine` where the listing shows none
  obtain ⟨snapshot, read, names, -⟩ :=
    h.2.2.2.2.2.2.2.1 [] (by simp [App.Serve.records, Linger.Display.Listing.records])
      (by simp [App.Serve.records, Linger.Display.Listing.records])
  simp only [Selector.Picker.ownList, Except.ok.injEq] at read
  subst read
  simp [App.Serve.records, Linger.Display.Listing.records] at names

theorem listing_exact_rejects_memory :
    ¬App.ListingExact Listing.rowFields Listing.rowText Listing.caption Listing.program Status.mark
        Status.icon Status.ofAttentionName Status.ofName Terminal.Render.textChar
        Terminal.Vt.charWidth Listing.columns Listing.cells App.Serve.records Listing.porcelain
        ExactJSON.encodeLines Selector.Picker.parseSnapshot Selector.Picker.Snapshot.row
        Remote.targetValid (fun (records : Session.Records) (_ : String) => records)
        Import.Resurrect.listed Status.classify := by
  intro h
  have :=
    ((h.2.2.2.2.2.2.2.2.1 ⟨[], [], [], [], [], []⟩ ⟨[], [], [], [], [], []⟩
              { name := "a", dir := "", line := 0 } [] (by simp)).2.2.2.2.1
          "a").mpr
      (Or.inl rfl)
  simp at this

theorem listing_exact_rejects_single :
    ¬App.ListingExact Listing.rowFields Listing.rowText Listing.caption Listing.program Status.mark
        Status.icon Status.ofAttentionName Status.ofName Terminal.Render.textChar
        Terminal.Vt.charWidth Listing.columns Listing.cells App.Serve.records Listing.porcelain
        ExactJSON.encodeLines Selector.Picker.parseSnapshot Selector.Picker.Snapshot.row
        Remote.targetValid Import.Resurrect.dismiss Import.Resurrect.listed
        (Status.single Status.classify) := by
  intro h
  obtain ⟨o, ho⟩ := h.2.2.2.2.2.2.2.2.2.1 .asked .working
  simp only [Status.single] at ho
  split at ho
  · split at ho
    · simp at ho
    · split at ho
      · simp_all
      · simp at ho
  · simp at ho

theorem chooser_explicit :
    Selector.Picker.Explicit Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
      Selector.Picker.matchCount View.hidden := Selector.Picker.explicit_holds

theorem chooser_explicit_rejects_fixed :
    ¬Selector.Picker.Explicit
        (fun (_ : Selector.Picker.State) (_ : Selector.Key) => Selector.Picker.Outcome.attach "s")
        Selector.Picker.enter Selector.Picker.relist Selector.Picker.matchCount View.hidden := by
  intro h
  -- the state a visit opens in lists nothing, so an attach is to no listed target
  exact absurd ((h.1 true [] _ rfl).1 .accept "s" rfl) (by simp [Selector.Picker.opening])

theorem chooser_explicit_rejects_empty :
    ¬Selector.Picker.Explicit
        (fun (_ : Selector.Picker.State) (_ : Selector.Key) => Selector.Picker.Outcome.create "")
        Selector.Picker.enter Selector.Picker.relist Selector.Picker.matchCount View.hidden :=
  fun h => ((h.1 true [] _ rfl).2.1 .accept "" rfl).2.2.2.1 rfl

theorem chooser_explicit_rejects_any :
    ¬Selector.Picker.Explicit
        (Selector.Picker.createsAny Selector.Picker.step Selector.Picker.matchCount)
        Selector.Picker.enter Selector.Picker.relist Selector.Picker.matchCount View.hidden :=
  -- entered with one row, the cursor on it, an Enter that creates from any row creates `main`
  Selector.Picker.createsAny_not_explicit View.hidden

theorem chooser_explicit_rejects_eof :
    ¬Selector.Picker.Explicit (Selector.Picker.eofCancels Selector.Picker.step)
        Selector.Picker.enter Selector.Picker.relist Selector.Picker.matchCount View.hidden :=
  -- a Ctrl-D that ended the visit whatever the query held would end one with a query typed
  Selector.Picker.eofCancels_not_explicit View.hidden

theorem chooser_explicit_rejects_cancel :
    ¬Selector.Picker.Explicit
        (fun (_ : Selector.Picker.State) (_ : Selector.Key) => Selector.Picker.Outcome.cancel)
        Selector.Picker.enter Selector.Picker.relist Selector.Picker.matchCount View.hidden := by
  -- a chooser that cancels on every key would end the visit it opens on an up
  intro h
  have up := (h.1 true [] _ rfl).2.2.2.1 .up
  simp at up

theorem chooser_explicit_rejects_clamped :
    ¬Selector.Picker.Explicit (Selector.Picker.clamped Selector.Picker.step) Selector.Picker.enter
        Selector.Picker.relist Selector.Picker.matchCount View.hidden :=
  -- of two rows, the second selected, a clamped down stays there, where the cycle selects the first
  Selector.Picker.clamped_not_explicit View.hidden

theorem chooser_explicit_rejects_length :
    ¬Selector.Picker.Explicit Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        (fun (s : Selector.Picker.State) => s.query.length) View.hidden := by
  intro h
  exact absurd ((h.1 true [] _ rfl).2.2.2.2.2 'a') (by simp [Selector.Picker.opening])

theorem chooser_explicit_rejects_short :
    ¬Selector.Picker.Explicit Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.matchCount (fun (_ : List String) => (1, [("a", 0)])) := by
  intro h
  exact absurd (h.2 []) (by simp)

end Linger
