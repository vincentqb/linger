module

public import Linger.App.CoreSpec
public import Linger.App.CoreCode.Cli
public import Linger.App.CoreCode.Json
public import Linger.Import.CoreCode.Resurrect
public import Linger.Target.CoreCode.Remote
public import Linger.Display.CoreCode.Listing
public import Linger.Display.CoreCode.Status
public import Linger.Selector.CoreCode.Picker
public import Linger.Session.CoreCode
public import Linger.Session.CoreCode.Process
public import Os.WorldSpec
public import Linger.Session.CoreSpec
public import Linger.Session.CoreCode.Machine
public import Linger.App.CoreSpec.Session
public import Linger.Session.WorldSpec
public import Linger.Target.CoreSpec
public import Terminal.CoreCode.Mediation
public import Terminal.CoreCode.Render
public import Terminal.CoreCode.Replay
public import Terminal.CoreSpec
import all Linger.App.Proofs.Api
import all Linger.App.Proofs.Cli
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
import Linger.Session.Proofs.Process
import all Linger.Session.Proofs.Driver
import all Linger.Session.Proofs.Record
import all Linger.Session.Proofs.Authority
import all Linger.Session.Proofs.Session
import Linger.Session.Proofs.Machine
import all Linger.Session.Proofs.Start
import all Linger.Session.Proofs.Wire
import Linger.Session.Proofs.Sockets
public import Linger.Session.CoreCode.Handoff
public import Linger.Session.CoreCode.Record
public import Linger.Session.CoreCode.Wire
public import Linger.Session.CoreCode.Start
public import Linger.Session.CoreCode.Sockets
public import Linger.Os.CoreCode.Env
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
import all Linger.App.Proofs.Json

/-! # Part 2 of `Challenge.lean`, authority and attribution: the proofs of its headline theorems and their kills

`Challenge.lean` states them; each proof cites the component theorems it restates, and
`Theorems.Solution` gathers every part for `./lake comparator`. -/

public section

namespace Linger

open Linger.Display Linger.Session Linger.Target Terminal

theorem fields_from_owners (reportedFg seenFg : UInt32 → Option Foreground)
    (foreground : Pty.Foreground reportedFg seenFg) (reportedEcho setEcho : UInt32 → Option Bool)
    (echo : Pty.Echo reportedEcho setEcho) (received : Nat → List (List UInt8) → List (List UInt8))
    (whole : Os.Dgram.Whole received) :
    App.FieldsFromOwners.of App.cli Session.impl Session.wire.feed Mediation.feed Vt.Vt.windowTitle
      reportedFg seenFg reportedEcho setEcho received :=
  App.fields_from_owners_holds foreground echo whole

private theorem fields_from_owners_rejects_named_twice_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners (App.Cli.namedTwice App.cli) State.boot Handoff.load
                    Session.step State.fieldList Session.infoFields State.metadata State.owned
                    State.seen State.terminal State.scanner State.roster State.client?
                    Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg
                    reportedEcho setEcho received := by
  -- a table that names `status` twice lists one of the keys a listing reads under no row
  intro h
  have := (App.FieldsFromOwners.quiet h).2.1 "status" (by decide)
  revert this
  decide

theorem fields_from_owners_rejects_named_twice :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of (App.Cli.namedTwice App.cli) Session.impl Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_named_twice_parts

private theorem fields_from_owners_rejects_reset_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load (fun (s : State) (_ : Event) => (State.boot s.terminal [] [], ([] : List (Effect Replay.Plan)))) State.fieldList Session.infoFields State.metadata State.owned State.seen State.terminal State.scanner State.roster State.client? Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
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

theorem fields_from_owners_rejects_reset :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.resets Session.impl) Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_reset_parts

private theorem fields_from_owners_rejects_reboot_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load (fun (_ : State) (_ : Event) => (State.boot (Vt.Vt.init 1 1) [] [], ([] : List (Effect Replay.Plan)))) State.fieldList Session.infoFields State.metadata State.owned State.seen State.terminal State.scanner State.roster State.client? Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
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

theorem fields_from_owners_rejects_reboot :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.reboots (Vt.Vt.init 1 1) Session.impl) Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_reboot_parts

private theorem fields_from_owners_rejects_rung_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load (fun (s : State) (_ : Event) => Session.step s (.ptyOut [0x07])) State.fieldList Session.infoFields State.metadata State.owned State.seen State.terminal State.scanner State.roster State.client? Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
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

theorem fields_from_owners_rejects_rung :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.rings Session.impl) Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_rung_parts

private theorem fields_from_owners_rejects_output_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load (Session.outputNotifies Session.step) State.fieldList Session.infoFields State.metadata State.owned State.seen State.terminal State.scanner State.roster State.client? Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- a session that reads its program's output as notifications is ready once it prints `READY=1`
  intro h
  have :=
    ((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.2.1 (Vt.Vt.init 1 1) [] []
        [.ptyOut [0x52, 0x45, 0x41, 0x44, 0x59, 0x3D, 0x31]] [] (by simp) rfl).1
  rw [Session.outputNotifies_ready] at this
  cases this

theorem fields_from_owners_rejects_output :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.outputNotifies Session.impl) Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_output_parts

private theorem fields_from_owners_rejects_forgotten_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load (Session.forgetsProgress Session.step) State.fieldList Session.infoFields State.metadata State.owned State.seen State.terminal State.scanner State.roster State.client? Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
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

theorem fields_from_owners_rejects_forgotten :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.forgetsProgress Session.impl) Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_forgotten_parts

private theorem fields_from_owners_rejects_rewritten_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load
                    (Session.rewritten
                      (fun (s : State) => State.boot s.terminal (Session.process.started "attach") [])
                      Session.step)
                    State.fieldList Session.infoFields State.metadata State.owned State.seen State.terminal
                    State.scanner State.roster State.client? Session.wire.feed Mediation.feed
                    Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- a client's bytes, as an attach sends, would make the session's starter `attach`
  intro h
  have kept :=
    App.FieldsFromOwners.step_fields_kept (App.FieldsFromOwners.quiet h)
      (Session.reach_boot State.boot Handoff.load _ (Vt.Vt.init 1 1) (Start.started "cli") [] [])
      (.bytes 0 [])
  simp only [Session.trace, Session.rewritten, (Session.boot_observed _ _ _).2.2.2.2.1] at kept
  simp [Start.started, recordField, maxFields] at kept

theorem fields_from_owners_rejects_rewritten :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.rewritten Session.process Session.impl) Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_rewritten_parts

private theorem fields_from_owners_rejects_unreported_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load Session.step State.fieldList (fun (_ : State) => ([] : List (String × String))) State.metadata State.owned State.seen State.terminal State.scanner State.roster State.client? Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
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

theorem fields_from_owners_rejects_unreported :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.unreported Session.impl) Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_unreported_parts

private theorem fields_from_owners_rejects_counted_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load Session.step State.fieldList (fun (s : State) => [("title", toString s.roster.length)]) State.metadata State.owned State.seen State.terminal State.scanner State.roster State.client? Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- a title read from the clients changes with a connection, which no source of it is
  intro h
  have owned :
    (Session.trace Session.step (State.boot (Vt.Vt.init 1 1) [] []) []).1.owned =
      (Session.trace Session.step (State.boot (Vt.Vt.init 1 1) [] []) [.connected 0]).1.owned :=
    (Session.step_owned_kept _ _ (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ h => by cases h)).symm
  have :=
    (App.FieldsFromOwners.quiet h).2.2.2.2.2.2.2.2.1 (Vt.Vt.init 1 1) (Vt.Vt.init 1 1) [] [] [] [] [.connected 0]
      (by simp) owned
  revert this
  simp [Session.trace, Session.step, State.roster, State.boot, App.Fields.owns, App.Fields.table,
    Session.maxClients]

theorem fields_from_owners_rejects_counted :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.counted Session.impl) Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_counted_parts

private theorem fields_from_owners_rejects_window_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load Session.step State.fieldList Session.infoFields State.metadata State.owned (Seen.windowed Session.infoFields State.seen) State.terminal State.scanner State.roster State.client? Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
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

theorem fields_from_owners_rejects_window :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.windowed Session.impl) Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_window_parts

private theorem fields_from_owners_rejects_error_working_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load Session.step State.fieldList Session.infoFields State.metadata State.owned (Seen.errorWorks State.seen) State.terminal State.scanner State.roster State.client? Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- an error read as progress under way is not the error the program declared
  intro h
  exact Session.errorWorks_declaredError
    ((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.1 (.boot (Vt.Vt.init 2 1) [] [])
        [.ptyOut (Session.report 0x32)] Session.declaredError rfl).1

theorem fields_from_owners_rejects_error_working :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.errorWorks Session.impl) Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_error_working_parts

private theorem fields_from_owners_rejects_pause_working_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load Session.step State.fieldList Session.infoFields State.metadata State.owned (Seen.pauseWorks State.seen) State.terminal State.scanner State.roster State.client? Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- a pause read as progress under way is not the pause the program declared
  intro h
  exact Session.pauseWorks_declaredPause
    ((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.1 (.boot (Vt.Vt.init 2 1) [] [])
        [.ptyOut (Session.report 0x34)] Session.declaredPause rfl).1

theorem fields_from_owners_rejects_pause_working :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.pauseWorks Session.impl) Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_pause_working_parts

private theorem fields_from_owners_rejects_any_output_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load Session.step State.fieldList Session.infoFields State.metadata State.owned (Seen.anyOutput Session.infoFields State.seen) State.terminal State.scanner State.roster State.client? Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- output that adds no line to the history, here none at all, is unseen by any output
  intro h
  have :=
    (((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.1 (.boot (Vt.Vt.init 2 1) [] []) []
          (State.boot (Vt.Vt.init 2 1) [] []) rfl).2.2.2.2.2 (.ptyOut [])).2.2.2.2.2.2.2.1 [] rfl
  rw [Session.anyOutput_output, Session.anyOutput_boot, Session.feed_nil_lines] at this
  simp at this

theorem fields_from_owners_rejects_any_output :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.anyOutput Session.impl) Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_any_output_parts

theorem writers_only (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8) :
    (Session.impl.reach o pre).all (fun s => (!Rights.inert (Session.impl.client? s id) || (Session.impl.step s (.bytes id chunk)).2.all (Effect.only id)) && (Session.impl.client? s id).all (fun c => !Unknown.only Session.wire.feed c chunk || (Session.impl.step s (.bytes id chunk)).2 == Unknown.refusals Session.wire.feed c id chunk) && (Session.impl.client? (Session.impl.step s ev).1 id).map Rights.of == Rights.after Session.wire.feed (Session.impl.client? s) (Session.impl.roster s).length ev id && (Session.impl.step s ev).2.filterMap Effect.ptySize == Size.owed Session.wire.feed (Session.impl.client? s) (Session.impl.roster s) ((Session.impl.screen s).colCount, (Session.impl.screen s).rowCount) ev && ((Session.impl.screen (Session.impl.step s (.bytes id chunk)).1).colCount, (Session.impl.screen (Session.impl.step s (.bytes id chunk)).1).rowCount) == Size.after Session.wire.feed (Session.impl.client? s) (Session.impl.roster s) ((Session.impl.screen s).colCount, (Session.impl.screen s).rowCount) (.bytes id chunk)) = true ∧ (Session.impl.reach o (pre ++ [.bytes id chunk])).map Session.impl.screen = (Session.impl.reach o pre).map (fun s => bif Rights.inert (Session.impl.client? s id) || (Session.impl.client? s id).any (Unknown.only Session.wire.feed · chunk) then Session.impl.screen s else Session.impl.screen (Session.impl.step s (.bytes id chunk)).1) :=
  Session.writers_only_holds Handoff.load (fun _ _ _ loaded => (Handoff.load_valid loaded).2.2.2.1)
    o pre ev id chunk

private theorem writers_only_rejects_kept_parts :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8),
        (Session.reach State.boot Handoff.load (Session.keepsInput Session.step) o pre).all
              (fun s =>
                (!Rights.inert (s.client? id) ||
                    ((Session.keepsInput Session.step) s (.bytes id chunk)).2.all
                      (Effect.only id)) &&
                  (s.client? id).all
                    (fun c =>
                      !Unknown.only Session.wire.feed c chunk ||
                        ((Session.keepsInput Session.step) s (.bytes id chunk)).2 ==
                          Unknown.refusals Session.wire.feed c id chunk) &&
                  (((Session.keepsInput Session.step) s ev).1.client? id).map Rights.of ==
                    Rights.after Session.wire.feed s.client? s.roster.length ev id &&
                  ((Session.keepsInput Session.step) s ev).2.filterMap Effect.ptySize ==
                    Size.owed Session.wire.feed s.client? s.roster
                      (s.terminal.colCount, s.terminal.rowCount) ev &&
                  (((Session.keepsInput Session.step) s (.bytes id chunk)).1.terminal.colCount,
                      ((Session.keepsInput Session.step) s
                          (.bytes id chunk)).1.terminal.rowCount) ==
                    Size.after Session.wire.feed s.client? s.roster
                      (s.terminal.colCount, s.terminal.rowCount) (.bytes id chunk)) =
            true ∧
          (Session.reach State.boot Handoff.load (Session.keepsInput Session.step) o
                  (pre ++ [.bytes id chunk])).map
              State.terminal =
            (Session.reach State.boot Handoff.load (Session.keepsInput Session.step) o pre).map
              (fun s =>
                bif
                    Rights.inert (s.client? id) ||
                      (s.client? id).any (Unknown.only Session.wire.feed · chunk) then
                  s.terminal
                else ((Session.keepsInput Session.step) s (.bytes id chunk)).1.terminal) := by
  -- a connection the session holds no record of sends `A`: the wrong step shows it
  intro h
  have shown :=
    congrArg (Option.map Vt.Vt.cursorPos)
      (h (.boot (Vt.Vt.init 10 1) [] []) [] (.connected 0) 0 [0x41]).2
  revert shown
  decide +kernel

theorem writers_only_rejects_kept :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8), ((Session.Machine.keepsInput Session.impl).reach o pre).all (fun s => (!Rights.inert ((Session.Machine.keepsInput Session.impl).client? s id) || ((Session.Machine.keepsInput Session.impl).step s (.bytes id chunk)).2.all (Effect.only id)) && ((Session.Machine.keepsInput Session.impl).client? s id).all (fun c => !Unknown.only Session.wire.feed c chunk || ((Session.Machine.keepsInput Session.impl).step s (.bytes id chunk)).2 == Unknown.refusals Session.wire.feed c id chunk) && ((Session.Machine.keepsInput Session.impl).client? ((Session.Machine.keepsInput Session.impl).step s ev).1 id).map Rights.of == Rights.after Session.wire.feed ((Session.Machine.keepsInput Session.impl).client? s) ((Session.Machine.keepsInput Session.impl).roster s).length ev id && ((Session.Machine.keepsInput Session.impl).step s ev).2.filterMap Effect.ptySize == Size.owed Session.wire.feed ((Session.Machine.keepsInput Session.impl).client? s) ((Session.Machine.keepsInput Session.impl).roster s) (((Session.Machine.keepsInput Session.impl).screen s).colCount, ((Session.Machine.keepsInput Session.impl).screen s).rowCount) ev && (((Session.Machine.keepsInput Session.impl).screen ((Session.Machine.keepsInput Session.impl).step s (.bytes id chunk)).1).colCount, ((Session.Machine.keepsInput Session.impl).screen ((Session.Machine.keepsInput Session.impl).step s (.bytes id chunk)).1).rowCount) == Size.after Session.wire.feed ((Session.Machine.keepsInput Session.impl).client? s) ((Session.Machine.keepsInput Session.impl).roster s) (((Session.Machine.keepsInput Session.impl).screen s).colCount, ((Session.Machine.keepsInput Session.impl).screen s).rowCount) (.bytes id chunk)) = true ∧ ((Session.Machine.keepsInput Session.impl).reach o (pre ++ [.bytes id chunk])).map (Session.Machine.keepsInput Session.impl).screen = ((Session.Machine.keepsInput Session.impl).reach o pre).map (fun s => bif Rights.inert ((Session.Machine.keepsInput Session.impl).client? s id) || ((Session.Machine.keepsInput Session.impl).client? s id).any (Unknown.only Session.wire.feed · chunk) then (Session.Machine.keepsInput Session.impl).screen s else (Session.Machine.keepsInput Session.impl).screen ((Session.Machine.keepsInput Session.impl).step s (.bytes id chunk)).1) :=
  writers_only_rejects_kept_parts

private theorem writers_only_rejects_watched_parts :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8),
        (Session.reach State.boot Handoff.load (Session.watcherSizes Session.wire.feed Session.step)
                  o pre).all
              (fun s =>
                (!Rights.inert (s.client? id) ||
                    ((Session.watcherSizes Session.wire.feed Session.step) s
                          (.bytes id chunk)).2.all
                      (Effect.only id)) &&
                  (s.client? id).all
                    (fun c =>
                      !Unknown.only Session.wire.feed c chunk ||
                        ((Session.watcherSizes Session.wire.feed Session.step) s
                              (.bytes id chunk)).2 ==
                          Unknown.refusals Session.wire.feed c id chunk) &&
                  (((Session.watcherSizes Session.wire.feed Session.step) s ev).1.client? id).map
                      Rights.of ==
                    Rights.after Session.wire.feed s.client? s.roster.length ev id &&
                  ((Session.watcherSizes Session.wire.feed Session.step) s ev).2.filterMap
                      Effect.ptySize ==
                    Size.owed Session.wire.feed s.client? s.roster
                      (s.terminal.colCount, s.terminal.rowCount) ev &&
                  (((Session.watcherSizes Session.wire.feed Session.step) s
                          (.bytes id chunk)).1.terminal.colCount,
                      ((Session.watcherSizes Session.wire.feed Session.step) s
                          (.bytes id chunk)).1.terminal.rowCount) ==
                    Size.after Session.wire.feed s.client? s.roster
                      (s.terminal.colCount, s.terminal.rowCount) (.bytes id chunk)) =
            true ∧
          (Session.reach State.boot Handoff.load
                  (Session.watcherSizes Session.wire.feed Session.step) o
                  (pre ++ [.bytes id chunk])).map
              State.terminal =
            (Session.reach State.boot Handoff.load
                  (Session.watcherSizes Session.wire.feed Session.step) o pre).map
              (fun s =>
                bif
                    Rights.inert (s.client? id) ||
                      (s.client? id).any (Unknown.only Session.wire.feed · chunk) then
                  s.terminal
                else
                  ((Session.watcherSizes Session.wire.feed Session.step) s
                      (.bytes id chunk)).1.terminal) := by
  -- a connection the session holds no record of sends a resize: the wrong step applies it
  intro h
  exact
    absurd (h (.boot (Vt.Vt.init 1 1) [] []) [] (.connected 0) 0 (Wire.encode (.resize 5 5))).1
      (by decide +kernel)

theorem writers_only_rejects_watched :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8), ((Session.Machine.watcherSizes Session.wire.feed Session.impl).reach o pre).all (fun s => (!Rights.inert ((Session.Machine.watcherSizes Session.wire.feed Session.impl).client? s id) || ((Session.Machine.watcherSizes Session.wire.feed Session.impl).step s (.bytes id chunk)).2.all (Effect.only id)) && ((Session.Machine.watcherSizes Session.wire.feed Session.impl).client? s id).all (fun c => !Unknown.only Session.wire.feed c chunk || ((Session.Machine.watcherSizes Session.wire.feed Session.impl).step s (.bytes id chunk)).2 == Unknown.refusals Session.wire.feed c id chunk) && ((Session.Machine.watcherSizes Session.wire.feed Session.impl).client? ((Session.Machine.watcherSizes Session.wire.feed Session.impl).step s ev).1 id).map Rights.of == Rights.after Session.wire.feed ((Session.Machine.watcherSizes Session.wire.feed Session.impl).client? s) ((Session.Machine.watcherSizes Session.wire.feed Session.impl).roster s).length ev id && ((Session.Machine.watcherSizes Session.wire.feed Session.impl).step s ev).2.filterMap Effect.ptySize == Size.owed Session.wire.feed ((Session.Machine.watcherSizes Session.wire.feed Session.impl).client? s) ((Session.Machine.watcherSizes Session.wire.feed Session.impl).roster s) (((Session.Machine.watcherSizes Session.wire.feed Session.impl).screen s).colCount, ((Session.Machine.watcherSizes Session.wire.feed Session.impl).screen s).rowCount) ev && (((Session.Machine.watcherSizes Session.wire.feed Session.impl).screen ((Session.Machine.watcherSizes Session.wire.feed Session.impl).step s (.bytes id chunk)).1).colCount, ((Session.Machine.watcherSizes Session.wire.feed Session.impl).screen ((Session.Machine.watcherSizes Session.wire.feed Session.impl).step s (.bytes id chunk)).1).rowCount) == Size.after Session.wire.feed ((Session.Machine.watcherSizes Session.wire.feed Session.impl).client? s) ((Session.Machine.watcherSizes Session.wire.feed Session.impl).roster s) (((Session.Machine.watcherSizes Session.wire.feed Session.impl).screen s).colCount, ((Session.Machine.watcherSizes Session.wire.feed Session.impl).screen s).rowCount) (.bytes id chunk)) = true ∧ ((Session.Machine.watcherSizes Session.wire.feed Session.impl).reach o (pre ++ [.bytes id chunk])).map (Session.Machine.watcherSizes Session.wire.feed Session.impl).screen = ((Session.Machine.watcherSizes Session.wire.feed Session.impl).reach o pre).map (fun s => bif Rights.inert ((Session.Machine.watcherSizes Session.wire.feed Session.impl).client? s id) || ((Session.Machine.watcherSizes Session.wire.feed Session.impl).client? s id).any (Unknown.only Session.wire.feed · chunk) then (Session.Machine.watcherSizes Session.wire.feed Session.impl).screen s else (Session.Machine.watcherSizes Session.wire.feed Session.impl).screen ((Session.Machine.watcherSizes Session.wire.feed Session.impl).step s (.bytes id chunk)).1) :=
  writers_only_rejects_watched_parts

private theorem writers_only_rejects_unsized_parts :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8),
        (Session.reach State.boot Handoff.load (Session.without Effect.resizes Session.step) o
                  pre).all
              (fun s =>
                (!Rights.inert (s.client? id) ||
                    ((Session.without Effect.resizes Session.step) s (.bytes id chunk)).2.all
                      (Effect.only id)) &&
                  (s.client? id).all
                    (fun c =>
                      !Unknown.only Session.wire.feed c chunk ||
                        ((Session.without Effect.resizes Session.step) s (.bytes id chunk)).2 ==
                          Unknown.refusals Session.wire.feed c id chunk) &&
                  (((Session.without Effect.resizes Session.step) s ev).1.client? id).map
                      Rights.of ==
                    Rights.after Session.wire.feed s.client? s.roster.length ev id &&
                  ((Session.without Effect.resizes Session.step) s ev).2.filterMap Effect.ptySize ==
                    Size.owed Session.wire.feed s.client? s.roster
                      (s.terminal.colCount, s.terminal.rowCount) ev &&
                  (((Session.without Effect.resizes Session.step) s
                          (.bytes id chunk)).1.terminal.colCount,
                      ((Session.without Effect.resizes Session.step) s
                          (.bytes id chunk)).1.terminal.rowCount) ==
                    Size.after Session.wire.feed s.client? s.roster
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
                      (s.client? id).any (Unknown.only Session.wire.feed · chunk) then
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

theorem writers_only_rejects_unsized :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8), ((Session.Machine.without Effect.resizes Session.impl).reach o pre).all (fun s => (!Rights.inert ((Session.Machine.without Effect.resizes Session.impl).client? s id) || ((Session.Machine.without Effect.resizes Session.impl).step s (.bytes id chunk)).2.all (Effect.only id)) && ((Session.Machine.without Effect.resizes Session.impl).client? s id).all (fun c => !Unknown.only Session.wire.feed c chunk || ((Session.Machine.without Effect.resizes Session.impl).step s (.bytes id chunk)).2 == Unknown.refusals Session.wire.feed c id chunk) && ((Session.Machine.without Effect.resizes Session.impl).client? ((Session.Machine.without Effect.resizes Session.impl).step s ev).1 id).map Rights.of == Rights.after Session.wire.feed ((Session.Machine.without Effect.resizes Session.impl).client? s) ((Session.Machine.without Effect.resizes Session.impl).roster s).length ev id && ((Session.Machine.without Effect.resizes Session.impl).step s ev).2.filterMap Effect.ptySize == Size.owed Session.wire.feed ((Session.Machine.without Effect.resizes Session.impl).client? s) ((Session.Machine.without Effect.resizes Session.impl).roster s) (((Session.Machine.without Effect.resizes Session.impl).screen s).colCount, ((Session.Machine.without Effect.resizes Session.impl).screen s).rowCount) ev && (((Session.Machine.without Effect.resizes Session.impl).screen ((Session.Machine.without Effect.resizes Session.impl).step s (.bytes id chunk)).1).colCount, ((Session.Machine.without Effect.resizes Session.impl).screen ((Session.Machine.without Effect.resizes Session.impl).step s (.bytes id chunk)).1).rowCount) == Size.after Session.wire.feed ((Session.Machine.without Effect.resizes Session.impl).client? s) ((Session.Machine.without Effect.resizes Session.impl).roster s) (((Session.Machine.without Effect.resizes Session.impl).screen s).colCount, ((Session.Machine.without Effect.resizes Session.impl).screen s).rowCount) (.bytes id chunk)) = true ∧ ((Session.Machine.without Effect.resizes Session.impl).reach o (pre ++ [.bytes id chunk])).map (Session.Machine.without Effect.resizes Session.impl).screen = ((Session.Machine.without Effect.resizes Session.impl).reach o pre).map (fun s => bif Rights.inert ((Session.Machine.without Effect.resizes Session.impl).client? s id) || ((Session.Machine.without Effect.resizes Session.impl).client? s id).any (Unknown.only Session.wire.feed · chunk) then (Session.Machine.without Effect.resizes Session.impl).screen s else (Session.Machine.without Effect.resizes Session.impl).screen ((Session.Machine.without Effect.resizes Session.impl).step s (.bytes id chunk)).1) :=
  writers_only_rejects_unsized_parts

private theorem writers_only_rejects_moded_parts :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8),
        (Session.reach State.boot Handoff.load Session.step o pre).all
              (fun s =>
                (!Rights.inert (Session.watchesUnsized State.client? s id) ||
                    (Session.step s (.bytes id chunk)).2.all (Effect.only id)) &&
                  (Session.watchesUnsized State.client? s id).all
                    (fun c =>
                      !Unknown.only Session.wire.feed c chunk ||
                        (Session.step s (.bytes id chunk)).2 ==
                          Unknown.refusals Session.wire.feed c id chunk) &&
                  (Session.watchesUnsized State.client? (Session.step s ev).1 id).map Rights.of ==
                    Rights.after Session.wire.feed (Session.watchesUnsized State.client? s)
                      s.roster.length ev id &&
                  (Session.step s ev).2.filterMap Effect.ptySize ==
                    Size.owed Session.wire.feed (Session.watchesUnsized State.client? s) s.roster
                      (s.terminal.colCount, s.terminal.rowCount) ev &&
                  ((Session.step s (.bytes id chunk)).1.terminal.colCount,
                      (Session.step s (.bytes id chunk)).1.terminal.rowCount) ==
                    Size.after Session.wire.feed (Session.watchesUnsized State.client? s) s.roster
                      (s.terminal.colCount, s.terminal.rowCount) (.bytes id chunk)) =
            true ∧
          (Session.reach State.boot Handoff.load Session.step o (pre ++ [.bytes id chunk])).map
              State.terminal =
            (Session.reach State.boot Handoff.load Session.step o pre).map
              (fun s =>
                bif
                    Rights.inert (Session.watchesUnsized State.client? s id) ||
                      (Session.watchesUnsized State.client? s id).any
                        (Unknown.only Session.wire.feed · chunk) then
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

theorem writers_only_rejects_moded :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8), ((Session.Machine.watchesUnsized Session.impl).reach o pre).all (fun s => (!Rights.inert ((Session.Machine.watchesUnsized Session.impl).client? s id) || ((Session.Machine.watchesUnsized Session.impl).step s (.bytes id chunk)).2.all (Effect.only id)) && ((Session.Machine.watchesUnsized Session.impl).client? s id).all (fun c => !Unknown.only Session.wire.feed c chunk || ((Session.Machine.watchesUnsized Session.impl).step s (.bytes id chunk)).2 == Unknown.refusals Session.wire.feed c id chunk) && ((Session.Machine.watchesUnsized Session.impl).client? ((Session.Machine.watchesUnsized Session.impl).step s ev).1 id).map Rights.of == Rights.after Session.wire.feed ((Session.Machine.watchesUnsized Session.impl).client? s) ((Session.Machine.watchesUnsized Session.impl).roster s).length ev id && ((Session.Machine.watchesUnsized Session.impl).step s ev).2.filterMap Effect.ptySize == Size.owed Session.wire.feed ((Session.Machine.watchesUnsized Session.impl).client? s) ((Session.Machine.watchesUnsized Session.impl).roster s) (((Session.Machine.watchesUnsized Session.impl).screen s).colCount, ((Session.Machine.watchesUnsized Session.impl).screen s).rowCount) ev && (((Session.Machine.watchesUnsized Session.impl).screen ((Session.Machine.watchesUnsized Session.impl).step s (.bytes id chunk)).1).colCount, ((Session.Machine.watchesUnsized Session.impl).screen ((Session.Machine.watchesUnsized Session.impl).step s (.bytes id chunk)).1).rowCount) == Size.after Session.wire.feed ((Session.Machine.watchesUnsized Session.impl).client? s) ((Session.Machine.watchesUnsized Session.impl).roster s) (((Session.Machine.watchesUnsized Session.impl).screen s).colCount, ((Session.Machine.watchesUnsized Session.impl).screen s).rowCount) (.bytes id chunk)) = true ∧ ((Session.Machine.watchesUnsized Session.impl).reach o (pre ++ [.bytes id chunk])).map (Session.Machine.watchesUnsized Session.impl).screen = ((Session.Machine.watchesUnsized Session.impl).reach o pre).map (fun s => bif Rights.inert ((Session.Machine.watchesUnsized Session.impl).client? s id) || ((Session.Machine.watchesUnsized Session.impl).client? s id).any (Unknown.only Session.wire.feed · chunk) then (Session.Machine.watchesUnsized Session.impl).screen s else (Session.Machine.watchesUnsized Session.impl).screen ((Session.Machine.watchesUnsized Session.impl).step s (.bytes id chunk)).1) :=
  writers_only_rejects_moded_parts

private theorem writers_only_rejects_silent_parts :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8),
        (Session.reach State.boot Handoff.load (Session.without Effect.refuses Session.step) o
                  pre).all
              (fun s =>
                (!Rights.inert (s.client? id) ||
                    ((Session.without Effect.refuses Session.step) s (.bytes id chunk)).2.all
                      (Effect.only id)) &&
                  (s.client? id).all
                    (fun c =>
                      !Unknown.only Session.wire.feed c chunk ||
                        ((Session.without Effect.refuses Session.step) s (.bytes id chunk)).2 ==
                          Unknown.refusals Session.wire.feed c id chunk) &&
                  (((Session.without Effect.refuses Session.step) s ev).1.client? id).map
                      Rights.of ==
                    Rights.after Session.wire.feed s.client? s.roster.length ev id &&
                  ((Session.without Effect.refuses Session.step) s ev).2.filterMap Effect.ptySize ==
                    Size.owed Session.wire.feed s.client? s.roster
                      (s.terminal.colCount, s.terminal.rowCount) ev &&
                  (((Session.without Effect.refuses Session.step) s
                          (.bytes id chunk)).1.terminal.colCount,
                      ((Session.without Effect.refuses Session.step) s
                          (.bytes id chunk)).1.terminal.rowCount) ==
                    Size.after Session.wire.feed s.client? s.roster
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
                      (s.client? id).any (Unknown.only Session.wire.feed · chunk) then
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

theorem writers_only_rejects_silent :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8), ((Session.Machine.without Effect.refuses Session.impl).reach o pre).all (fun s => (!Rights.inert ((Session.Machine.without Effect.refuses Session.impl).client? s id) || ((Session.Machine.without Effect.refuses Session.impl).step s (.bytes id chunk)).2.all (Effect.only id)) && ((Session.Machine.without Effect.refuses Session.impl).client? s id).all (fun c => !Unknown.only Session.wire.feed c chunk || ((Session.Machine.without Effect.refuses Session.impl).step s (.bytes id chunk)).2 == Unknown.refusals Session.wire.feed c id chunk) && ((Session.Machine.without Effect.refuses Session.impl).client? ((Session.Machine.without Effect.refuses Session.impl).step s ev).1 id).map Rights.of == Rights.after Session.wire.feed ((Session.Machine.without Effect.refuses Session.impl).client? s) ((Session.Machine.without Effect.refuses Session.impl).roster s).length ev id && ((Session.Machine.without Effect.refuses Session.impl).step s ev).2.filterMap Effect.ptySize == Size.owed Session.wire.feed ((Session.Machine.without Effect.refuses Session.impl).client? s) ((Session.Machine.without Effect.refuses Session.impl).roster s) (((Session.Machine.without Effect.refuses Session.impl).screen s).colCount, ((Session.Machine.without Effect.refuses Session.impl).screen s).rowCount) ev && (((Session.Machine.without Effect.refuses Session.impl).screen ((Session.Machine.without Effect.refuses Session.impl).step s (.bytes id chunk)).1).colCount, ((Session.Machine.without Effect.refuses Session.impl).screen ((Session.Machine.without Effect.refuses Session.impl).step s (.bytes id chunk)).1).rowCount) == Size.after Session.wire.feed ((Session.Machine.without Effect.refuses Session.impl).client? s) ((Session.Machine.without Effect.refuses Session.impl).roster s) (((Session.Machine.without Effect.refuses Session.impl).screen s).colCount, ((Session.Machine.without Effect.refuses Session.impl).screen s).rowCount) (.bytes id chunk)) = true ∧ ((Session.Machine.without Effect.refuses Session.impl).reach o (pre ++ [.bytes id chunk])).map (Session.Machine.without Effect.refuses Session.impl).screen = ((Session.Machine.without Effect.refuses Session.impl).reach o pre).map (fun s => bif Rights.inert ((Session.Machine.without Effect.refuses Session.impl).client? s id) || ((Session.Machine.without Effect.refuses Session.impl).client? s id).any (Unknown.only Session.wire.feed · chunk) then (Session.Machine.without Effect.refuses Session.impl).screen s else (Session.Machine.without Effect.refuses Session.impl).screen ((Session.Machine.without Effect.refuses Session.impl).step s (.bytes id chunk)).1) :=
  writers_only_rejects_silent_parts

theorem input_unrecorded (o : Origin Vt.Vt) (evs evs' : List Event)
    (framed : ∀ ev ∈ evs, Framed Session.wire.encode ev)
    (typed : Typed Session.wire.encode evs evs') :
    Session.impl.reach o evs = Session.impl.reach o evs' ∧ (Session.impl.start o).map (fun s => (Session.trace Session.impl.step s evs).2.map Effect.blind) = (Session.impl.start o).map (fun s => (Session.trace Session.impl.step s evs').2.map Effect.blind) :=
  Session.input_unrecorded_holds Handoff.load (fun _ _ _ => Session.load_whole) o evs evs' framed
    typed

private theorem input_unrecorded_rejects_kept_parts :
    ¬∀ (o : Origin Vt.Vt) (evs evs' : List Event),
        (∀ ev ∈ evs, Framed Session.wire.encode ev) →
          Typed Session.wire.encode evs evs' →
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
      Framed Session.wire.encode ev := by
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

theorem input_unrecorded_rejects_kept :
    ¬∀ (o : Origin Vt.Vt) (evs evs' : List Event), (∀ ev ∈ evs, Framed Session.wire.encode ev) → Typed Session.wire.encode evs evs' → (Session.Machine.keepsInput Session.impl).reach o evs = (Session.Machine.keepsInput Session.impl).reach o evs' ∧ ((Session.Machine.keepsInput Session.impl).start o).map (fun s => (Session.trace (Session.Machine.keepsInput Session.impl).step s evs).2.map Effect.blind) = ((Session.Machine.keepsInput Session.impl).start o).map (fun s => (Session.trace (Session.Machine.keepsInput Session.impl).step s evs').2.map Effect.blind) :=
  input_unrecorded_rejects_kept_parts

theorem render_table_head (members : List (String × ExactJSON.Value)) :
    (ExactJSON.Value.render (.table members.toArray)).toList.head? = some '{' := by
  rw [show members.toArray = (⟨members⟩ : Array (String × ExactJSON.Value)) from rfl,
    ExactJSON.Value.text_table]
  rfl

theorem listing_exact :
    App.ListingExact Display.listing Display.status Terminal.Render.textChar Terminal.Vt.charWidth
      App.Serve.json ExactJSON.encodeLines Selector.impl Target.impl Import.impl := App.listing_exact_holds

theorem listing_exact_rejects_reply :
    ¬App.ListingExact (Display.Listings.asReplied Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl
        Import.impl := fun h =>
  absurd (h.1 "s" []) (by simp [Display.Listings.asReplied])

theorem listing_exact_rejects_every_field :
    ¬App.ListingExact (Display.Listings.everyField Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl
        Import.impl := by
  intro h
  have :=
    h.2.1 none {} [("label.k", "a")] [("label.k", "b")] (by simp [Listing.sources, List.lookup])
  simp [Display.Listings.everyField] at this

theorem listing_exact_rejects_described :
    ¬App.ListingExact (Display.Listings.described Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl
        Import.impl := by
  intro h
  have := (h.2.2.1 [("description", "d"), ("title", "t")]).1 (by simp [List.lookup])
  simp [Display.Listings.described, List.lookup] at this

theorem listing_exact_rejects_overflow :
    ¬App.ListingExact
        (Display.Listings.overflowing Display.status Terminal.Render.textChar Display.listing)
        Display.status Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json
        ExactJSON.encodeLines Selector.impl Target.impl
        Import.impl := by
  intro h
  have := (h.2.2.2.1 (some 0) {} []).2 0 rfl
  exact absurd this (by decide)

theorem listing_exact_rejects_join :
    ¬App.ListingExact (Display.Listings.joined Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl
        Import.impl := by
  intro h
  have := (h.2.2.2.2.1 {} []).2 (by decide)
  simp [Display.Listings.joined, Listing.Layout.spans] at this

theorem listing_exact_rejects_all :
    ¬App.ListingExact (Display.Listings.oneCell Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl
        Import.impl := by
  intro h
  have := h.2.2.2.2.2.1 0 [("x", "a")] [] (by decide)
  simp [Display.Listings.oneCell] at this

theorem listing_exact_rejects_tsv :
    ¬App.ListingExact (Display.Listings.tsv Display.listing) Display.status Terminal.Render.textChar
        Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines Selector.impl Target.impl Import.impl := by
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
    ((App.Serve.json.records [[("name", "a")]]).toArray.map ExactJSON.toValue).toList =
      [ExactJSON.toValue
          (Listing.Record.ofRow
            [("name".map Terminal.Render.textChar, "a".map Terminal.Render.textChar)])] := by
    simp only [Array.toList_map, App.Serve.json_records]
    rfl
  rw [ExactJSON.encodeLines_eq, ExactJSON.renderLines_eq, lines] at same
  simp only [List.map_cons, List.map_nil, String.join_cons, String.join_nil, String.append_empty,
    String.toList_append, List.head?_append, opens, Option.some_or] at same
  simp [Display.Listings.tsv, Listing.tsv] at same

theorem listing_exact_rejects_own :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar Terminal.Vt.charWidth
        App.Serve.json ExactJSON.encodeLines (Selector.Machine.ownList Selector.impl)
        Target.impl Import.impl := by
  intro h
  -- a chooser that read a list of its own would show a session `mine` where the listing shows none
  obtain ⟨snapshot, read, names, -⟩ :=
    h.2.2.2.2.2.2.2.1 []
      (by simp [App.Serve.json_records, App.Serve.records, Linger.Display.Listing.records])
      (by simp [App.Serve.json_records, App.Serve.records, Linger.Display.Listing.records])
  simp only [Selector.Machine.ownList, Selector.Picker.ownList, Except.ok.injEq] at read
  subst read
  simp [App.Serve.json_records, App.Serve.records, Linger.Display.Listing.records] at names

theorem listing_exact_rejects_memory :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar Terminal.Vt.charWidth
        App.Serve.json ExactJSON.encodeLines Selector.impl Target.impl
        (Import.Importer.recordsNothing Import.impl) := by
  intro h
  have :=
    ((h.2.2.2.2.2.2.2.2.1 ⟨[], [], [], [], [], []⟩ ⟨[], [], [], [], [], []⟩
              { name := "a", dir := "", line := 0 } []
              (by simp [Import.Importer.recordsNothing])).2.2.2.2.1
          "a").mpr
      (Or.inl rfl)
  simp [Import.Importer.recordsNothing] at this

theorem listing_exact_rejects_single :
    ¬App.ListingExact Display.listing (Display.Statuses.single Display.status)
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl
        Import.impl := by
  intro h
  obtain ⟨o, ho⟩ := h.2.2.2.2.2.2.2.2.2.1 .asked .working
  simp only [Display.Statuses.single, Status.single] at ho
  split at ho
  · split at ho
    · simp at ho
    · split at ho
      · simp_all
      · simp at ho
  · simp at ho

theorem chooser_explicit :
    Selector.Picker.Explicit Selector.impl Display.listing := Selector.Picker.explicit_holds

theorem chooser_explicit_rejects_fixed :
    ¬Selector.Picker.Explicit (Selector.Machine.fixed Selector.impl)
        Display.listing := by
  intro h
  -- the state a visit opens in lists nothing, so an attach is to no listed target
  exact absurd ((h.1 true [] _ rfl).1 .accept "s" rfl) (by simp [Selector.Picker.opening])

theorem chooser_explicit_rejects_empty :
    ¬Selector.Picker.Explicit (Selector.Machine.createsEmpty Selector.impl)
        Display.listing :=
  fun h => ((h.1 true [] _ rfl).2.1 .accept "" rfl).2.2.2.1 rfl

theorem chooser_explicit_rejects_any :
    ¬Selector.Picker.Explicit (Selector.Machine.createsAny Selector.impl)
        Display.listing :=
  -- entered with one row, the cursor on it, an Enter that creates from any row creates `main`
  Selector.Picker.createsAny_not_explicit Display.listing

theorem chooser_explicit_rejects_eof :
    ¬Selector.Picker.Explicit (Selector.Machine.eofCancels Selector.impl)
        Display.listing :=
  -- a Ctrl-D that ended the visit whatever the query held would end one with a query typed
  Selector.Picker.eofCancels_not_explicit Display.listing

theorem chooser_explicit_rejects_cancel :
    ¬Selector.Picker.Explicit (Selector.Machine.cancelling Selector.impl)
        Display.listing := by
  -- a chooser that cancels on every key would end the visit it opens on an up
  intro h
  have up := (h.1 true [] _ rfl).2.2.2.1 .up
  simp [Selector.Machine.cancelling] at up

theorem chooser_explicit_rejects_clamped :
    ¬Selector.Picker.Explicit (Selector.Machine.clamped Selector.impl) Display.listing :=
  -- of two rows, the second selected, a clamped down stays there, where the cycle selects the first
  Selector.Picker.clamped_not_explicit Display.listing

theorem chooser_explicit_rejects_length :
    ¬Selector.Picker.Explicit (Selector.Machine.queryLength Selector.impl) Display.listing := by
  intro h
  exact
    absurd ((h.1 true [] _ rfl).2.2.2.2.2 'a')
      (by simp [Selector.Machine.queryLength, Selector.Picker.opening])

theorem chooser_explicit_rejects_short :
    ¬Selector.Picker.Explicit Selector.impl (Display.Listings.shortHidden Display.listing) := by
  intro h
  exact absurd (h.2 []) (by simp [Display.Listings.shortHidden])

theorem user_alone :
    Os.env.dirMode = 0o700 ∧ Os.env.fileMode = 0o600 ∧
      ∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true :=
  ⟨Os.Env.dirMode_eq, Os.Env.fileMode_eq, Session.listens_unix⟩

theorem user_alone_rejects_shared_dirs :
    ¬((Os.Env.sharedDirs Os.env).dirMode = 0o700 ∧ (Os.Env.sharedDirs Os.env).fileMode = 0o600 ∧
        ∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true) :=
  fun h => absurd h.1 (by decide)

theorem user_alone_rejects_shared_files :
    ¬((Os.Env.sharedFiles Os.env).dirMode = 0o700 ∧ (Os.Env.sharedFiles Os.env).fileMode = 0o600 ∧
        ∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true) :=
  fun h => absurd h.2.1 (by decide)

theorem user_alone_rejects_tcp :
    ¬(Os.env.dirMode = 0o700 ∧
        Os.env.fileMode = 0o600 ∧
        ∀ (dir id : String),
          ((Process.listensTcp Session.process).listens dir id).all (·.port.isNone) = true) := by
  -- a daemon that listened on TCP port 8080 besides would listen on an IP port
  intro h
  have tcp := h.2.2 "" ""
  simp [Process.listensTcp, Session.listensTcp, Os.Listen.Endpoint.port] at tcp

end Linger
