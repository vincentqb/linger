module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.Wrong
public import Linger.App.CoreCode.Cli
public import Linger.Session.CoreCode
public import Linger.Session.CoreCode.Process
public import Os.WorldSpec
public import Linger.Session.CoreSpec
public import Linger.Session.CoreSpec.Wrong
public import Linger.Session.CoreCode.Machine
public import Linger.App.CoreSpec.Session
public import Linger.Session.WorldSpec
public import Linger.Target.CoreSpec
public import Terminal.CoreCode.Mediation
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
import all Linger.Session.Proofs.Status
import Linger.Session.Proofs.Machine
import all Linger.Session.Proofs.Start
import all Linger.Session.Proofs.Wire
import all Linger.Session.CoreSpec
public import Linger.Session.CoreCode.Handoff
public import Linger.Session.CoreCode.Record
public import Linger.Session.CoreCode.Wire
public import Linger.Session.CoreCode.Start
public import Linger.Session.CoreCode.Sockets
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
    App.FieldsFromOwners.of App.cli Session.impl Mediation.feed Vt.Vt.windowTitle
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
                    State.seen State.terminal State.scanner State.peers State.client?
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg
                    reportedEcho setEcho received := by
  -- a table that gives the description to the rename too gives its command two fields
  intro h
  have shared :=
    ((App.FieldsFromOwners.quiet h).2.2.2.1
        ⟨"name", .human, .user .rename, "what the user calls the session"⟩
        (by simp [App.Cli.namedTwice, App.cli_fields, App.Fields.table]) .rename rfl).2
      ⟨"description", .human, .user .rename, "what the user calls the session"⟩
      (by simp [App.Cli.namedTwice, App.cli_fields, App.Fields.table]) rfl
  revert shared
  decide

theorem fields_from_owners_rejects_named_twice :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of (App.Cli.namedTwice App.cli) Session.impl Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_named_twice_parts

private theorem fields_from_owners_rejects_reset_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load (fun (s : State) (_ : Event) => (State.boot s.terminal [] [], ([] : List (Effect Replay.Plan)))) State.fieldList Session.infoFields State.metadata State.owned State.seen State.terminal State.scanner State.peers State.client? Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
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
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.resets Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_reset_parts

private theorem fields_from_owners_rejects_reboot_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load (fun (_ : State) (_ : Event) => (State.boot (Vt.Vt.init 1 1) [] [], ([] : List (Effect Replay.Plan)))) State.fieldList Session.infoFields State.metadata State.owned State.seen State.terminal State.scanner State.peers State.client? Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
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
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.reboots (Vt.Vt.init 1 1) Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_reboot_parts

private theorem fields_from_owners_rejects_rung_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load (fun (s : State) (_ : Event) => Session.step s (.ptyOut [0x07])) State.fieldList Session.infoFields State.metadata State.owned State.seen State.terminal State.scanner State.peers State.client? Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- a session that rings the bell on a client's message asks, with no output and no look
  intro h
  rcases
    (((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.1 (.boot (Vt.Vt.init 80 24) [] []) []
          (State.boot (Vt.Vt.init 80 24) [] []) rfl).2.2.2.2.2 (.msg 0 .info)).2.2.2.2.1 0 .info
        rfl with
    kept | ⟨-, ⟨c, hc⟩, -⟩
  · have := congrArg Owned.asks kept
    simp only at this
    rw [Session.rung_asks] at this
    cases this
  · cases hc

theorem fields_from_owners_rejects_rung :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.rings Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_rung_parts

private theorem fields_from_owners_rejects_output_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load (Session.outputNotifies Session.step) State.fieldList Session.infoFields State.metadata State.owned State.seen State.terminal State.scanner State.peers State.client? Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- a session that reads its program's output as notifications is ready once it prints `READY=1`
  intro h
  have :=
    ((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.2.1 (Vt.Vt.init 1 1) [] []
        [.ptyOut [0x52, 0x45, 0x41, 0x44, 0x59, 0x3D, 0x31]] [] (by simp) rfl).1
  rw [Session.outputNotifies_ready] at this
  cases this

theorem fields_from_owners_rejects_output :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.outputNotifies Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_output_parts

private theorem fields_from_owners_rejects_forgotten_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load (Session.forgetsProgress Session.step) State.fieldList Session.infoFields State.metadata State.owned State.seen State.terminal State.scanner State.peers State.client? Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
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
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.forgetsProgress Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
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
                    State.scanner State.peers State.client? Mediation.feed
                    Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- a client's message, as an attach is, would make the session's starter `attach`
  intro h
  have kept :=
    App.FieldsFromOwners.step_fields_kept (App.FieldsFromOwners.quiet h)
      (Session.reach_boot State.boot Handoff.load _ (Vt.Vt.init 1 1) (Start.started "cli") [] [])
      (.msg 0 .info)
  simp only [Session.trace, Session.rewritten, (Session.boot_observed _ _ _).2.2.2.2.1] at kept
  simp [Start.started, recordField, maxFields] at kept

theorem fields_from_owners_rejects_rewritten :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.rewritten Session.process Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_rewritten_parts

private theorem fields_from_owners_rejects_unreported_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load Session.step State.fieldList (fun (_ : State) => ([] : List (String × String))) State.metadata State.owned State.seen State.terminal State.scanner State.peers State.client? Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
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
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.unreported Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_unreported_parts

private theorem fields_from_owners_rejects_counted_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load Session.step State.fieldList (fun (s : State) => [("title", toString s.peers.length)]) State.metadata State.owned State.seen State.terminal State.scanner State.peers State.client? Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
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
  simp [Session.trace, Session.step, State.peers, State.boot, App.Fields.owns, App.Fields.table,
    Session.maxClients]

theorem fields_from_owners_rejects_counted :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.counted Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_counted_parts

private theorem fields_from_owners_rejects_window_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load Session.step State.fieldList Session.infoFields State.metadata State.owned (Seen.windowed Session.infoFields State.seen) State.terminal State.scanner State.peers State.client? Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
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
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.windowed Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_window_parts

private theorem fields_from_owners_rejects_error_working_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load Session.step State.fieldList Session.infoFields State.metadata State.owned (Seen.errorWorks State.seen) State.terminal State.scanner State.peers State.client? Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- an error read as progress under way is not the error the program declared
  intro h
  exact Session.errorWorks_declaredError
    ((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.1 (.boot (Vt.Vt.init 2 1) [] [])
        [.ptyOut (Session.report 0x32)] Session.declaredError rfl).1

theorem fields_from_owners_rejects_error_working :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.errorWorks Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_error_working_parts

private theorem fields_from_owners_rejects_pause_working_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load Session.step State.fieldList Session.infoFields State.metadata State.owned (Seen.pauseWorks State.seen) State.terminal State.scanner State.peers State.client? Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- a pause read as progress under way is not the pause the program declared
  intro h
  exact Session.pauseWorks_declaredPause
    ((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.1 (.boot (Vt.Vt.init 2 1) [] [])
        [.ptyOut (Session.report 0x34)] Session.declaredPause rfl).1

theorem fields_from_owners_rejects_pause_working :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.pauseWorks Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_pause_working_parts

private theorem fields_from_owners_rejects_any_output_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load Session.step State.fieldList Session.infoFields State.metadata State.owned (Seen.anyOutput Session.infoFields State.seen) State.terminal State.scanner State.peers State.client? Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- output that adds no line to the history, here none at all, is unseen by any output
  intro h
  have :=
    (((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.1 (.boot (Vt.Vt.init 2 1) [] []) []
          (State.boot (Vt.Vt.init 2 1) [] []) rfl).2.2.2.2.2 (.ptyOut [])).2.2.2.2.2.2.2.1 [] rfl
  rw [Session.anyOutput_output, Session.anyOutput_boot, Session.feed_nil_lines] at this
  simp at this

theorem fields_from_owners_rejects_any_output :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.anyOutput Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_any_output_parts

private theorem fields_from_owners_rejects_unlisted_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners (App.Cli.unlisted App.cli) State.boot Handoff.load
                    Session.step State.fieldList Session.infoFields State.metadata State.owned
                    State.seen State.terminal State.scanner State.peers State.client?
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg
                    reportedEcho setEcho received := by
  -- a table without `status` lists one of the keys a listing reads under no row
  intro h
  obtain ⟨f, kept, named⟩ := List.mem_map.mp ((App.FieldsFromOwners.quiet h).2.1 "status" (by decide))
  have := (List.mem_filter.mp kept).2
  simp [named] at this

theorem fields_from_owners_rejects_unlisted :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of (App.Cli.unlisted App.cli) Session.impl Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_unlisted_parts

private theorem fields_from_owners_rejects_detach_owns_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners (App.Cli.detachOwnsClients App.cli) State.boot
                    Handoff.load Session.step State.fieldList Session.infoFields State.metadata
                    State.owned State.seen State.terminal State.scanner State.peers State.client?
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg
                    reportedEcho setEcho received := by
  -- a table that gives who watches the session to `detach`, whose command writes no field
  intro h
  have writes :=
    ((App.FieldsFromOwners.quiet h).2.2.2.1
        ⟨"clients", .human, .user .detach, "who watches the session"⟩
        (by simp [App.Cli.detachOwnsClients, App.cli_fields, App.Fields.table]) .detach rfl).1
  revert writes
  decide

theorem fields_from_owners_rejects_detach_owns :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of (App.Cli.detachOwnsClients App.cli) Session.impl Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_detach_owns_parts

private theorem fields_from_owners_rejects_kept_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load
                    (Session.keepsInput Session.step) State.fieldList Session.infoFields
                    State.metadata State.owned State.seen State.terminal State.scanner State.peers
                    State.client? Mediation.feed Vt.Vt.windowTitle reportedFg seenFg
                    reportedEcho setEcho received := by
  -- a line typed into a session nobody watches reaches its screen as output, whose new line
  -- raises what is unseen with no output
  intro h
  have raised :=
    (((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.1 (.boot (Vt.Vt.init 1 1) [] []) []
            (State.boot (Vt.Vt.init 1 1) [] []) rfl).2.2.2.2.2
          (.msg 0 (.input [0x0A]))).2.2.2.2.2.2.2.2.2
      (fun _ h => by cases h)
  revert raised
  decide +kernel

theorem fields_from_owners_rejects_kept :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.keepsInput Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_kept_parts

private theorem fields_from_owners_rejects_listed_twice_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners (App.Cli.listedTwice App.cli) State.boot Handoff.load
                    Session.step State.fieldList Session.infoFields State.metadata State.owned
                    State.seen State.terminal State.scanner State.peers State.client? Mediation.feed
                    Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- a table that lists `pid` twice lists a key twice
  intro h
  have nodup := (App.FieldsFromOwners.quiet h).1
  revert nodup
  simp [App.Cli.listedTwice, App.cli_fields, App.Fields.table]

theorem fields_from_owners_rejects_listed_twice :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of (App.Cli.listedTwice App.cli) Session.impl Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_listed_twice_parts

private theorem fields_from_owners_rejects_human_pid_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners (App.Cli.humanPid App.cli) State.boot Handoff.load
                    Session.step State.fieldList Session.infoFields State.metadata State.owned
                    State.seen State.terminal State.scanner State.peers State.client? Mediation.feed
                    Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- a table that marks `pid` human marks human a field no human row prints
  intro h
  have shown :=
    ((App.FieldsFromOwners.quiet h).2.2.1 ⟨"pid", .human, .linger, "the program's process"⟩
        (by simp [App.Cli.humanPid, App.cli_fields, App.Fields.table])).1 rfl
  revert shown
  decide

theorem fields_from_owners_rejects_human_pid :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of (App.Cli.humanPid App.cli) Session.impl Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_human_pid_parts

private theorem fields_from_owners_rejects_machine_status_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners (App.Cli.machineStatus App.cli) State.boot Handoff.load
                    Session.step State.fieldList Session.infoFields State.metadata State.owned
                    State.seen State.terminal State.scanner State.peers State.client? Mediation.feed
                    Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- a table that marks `status` a machine field does not mark human a field a human row prints
  intro h
  have human :=
    ((App.FieldsFromOwners.quiet h).2.2.1 ⟨"status", .machine, .linger, "what the session is"⟩
        (by simp [App.Cli.machineStatus, App.cli_fields, App.Fields.table])).2
      (by decide)
  cases human

theorem fields_from_owners_rejects_machine_status :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of (App.Cli.machineStatus App.cli) Session.impl Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_machine_status_parts

private theorem fields_from_owners_rejects_forgotten_fields_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli (fun vt _ metadata => State.boot vt [] metadata)
                    Handoff.load Session.step State.fieldList Session.infoFields State.metadata
                    State.owned State.seen State.terminal State.scanner State.peers State.client?
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  -- a boot with a description holds no field of its own
  intro h
  have kept := (App.FieldsFromOwners.quiet h).2.2.2.2.1 (Vt.Vt.init 1 1) [("description", "d")] []
  rw [(Session.boot_observed _ _ _).2.2.2.2.1] at kept
  simp [recordField, maxFields] at kept

theorem fields_from_owners_rejects_forgotten_fields :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.forgetsFields Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_forgotten_fields_parts

private theorem fields_from_owners_rejects_hidden_fields_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load Session.step State.fieldList
                    (fun s => (Session.infoFields s).filter fun kv => !recordField kv.1)
                    State.metadata State.owned State.seen State.terminal State.scanner State.peers
                    State.client? Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho
                    setEcho received := by
  -- a boot with a description lists it under no key of the record's own
  intro h
  obtain ⟨rest, prefixed, own⟩ :=
    (App.FieldsFromOwners.quiet h).2.2.2.2.2.1 (Vt.Vt.init 1 1) [("description", "d")] [] []
  simp only [Session.trace, List.nil_append] at prefixed own
  rw [← prefixed, List.filter_filter, (Session.boot_observed _ _ _).2.2.2.2.1] at own
  simp only [Bool.and_not_self] at own
  rw [List.filter_eq_nil_iff.mpr fun _ _ => Bool.false_ne_true] at own
  simp [recordField, maxFields] at own

theorem fields_from_owners_rejects_hidden_fields :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.hidesFields Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_hidden_fields_parts

private theorem fields_from_owners_rejects_never_asks_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load Session.step State.fieldList
                    Session.infoFields State.metadata State.owned
                    (Session.Seen.neverAsks State.seen) State.terminal State.scanner State.peers
                    State.client? Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho
                    setEcho received := by
  -- a program that rang the bell asks, though the wrong reading says it does not
  intro h
  have asks :=
    ((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.1 (.boot (Vt.Vt.init 80 24) [] []) [.ptyOut [0x07]]
        _ (Session.reach_boot _ _ _ _ _ _ _)).2.2.1
  simp only [Session.trace, List.append_nil] at asks
  rw [Session.rung_asks] at asks
  cases asks

theorem fields_from_owners_rejects_never_asks :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.neverAsks Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_never_asks_parts

private theorem fields_from_owners_rejects_no_fgpid_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load Session.step State.fieldList
                    (fun s => (Session.infoFields s).filter (·.1 != "fgpid")) State.metadata
                    State.owned State.seen State.terminal State.scanner State.peers State.client?
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  -- a reading of a terminal whose foreground is a shell lists no `fgpid`
  intro h
  obtain ⟨_, -, -, missing, -⟩ :=
    ((h (fun _ => some ⟨1, ["sh"], "/"⟩) (fun _ => some ⟨1, ["sh"], "/"⟩) (fun _ _ found => found)
            (fun _ => none) (fun _ => none) (fun _ _ found => found) (fun _ sent => sent)
            fun _ _ _ => rfl).2.2.2.2.2.2.1
        (.boot (Vt.Vt.init 1 1) [] []) [] (State.boot (Vt.Vt.init 1 1) [] []) rfl).2.2.2.1 0
      { nowMs := 0, wallS := 0, login := false, foreground := some ⟨1, ["sh"], "/"⟩ }
      ⟨1, ["sh"], "/"⟩ rfl rfl
  simp at missing

theorem fields_from_owners_rejects_no_fgpid :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.omits "fgpid" Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_no_fgpid_parts

private theorem fields_from_owners_rejects_no_fgdir_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load Session.step State.fieldList
                    (fun s => (Session.infoFields s).filter (·.1 != "fgdir")) State.metadata
                    State.owned State.seen State.terminal State.scanner State.peers State.client?
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  -- a reading of a terminal whose foreground is a shell lists no `fgdir`
  intro h
  obtain ⟨_, -, -, -, missing⟩ :=
    ((h (fun _ => some ⟨1, ["sh"], "/"⟩) (fun _ => some ⟨1, ["sh"], "/"⟩) (fun _ _ found => found)
            (fun _ => none) (fun _ => none) (fun _ _ found => found) (fun _ sent => sent)
            fun _ _ _ => rfl).2.2.2.2.2.2.1
        (.boot (Vt.Vt.init 1 1) [] []) [] (State.boot (Vt.Vt.init 1 1) [] []) rfl).2.2.2.1 0
      { nowMs := 0, wallS := 0, login := false, foreground := some ⟨1, ["sh"], "/"⟩ }
      ⟨1, ["sh"], "/"⟩ rfl rfl
  simp at missing

theorem fields_from_owners_rejects_no_fgdir :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.omits "fgdir" Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_no_fgdir_parts

private theorem fields_from_owners_rejects_no_echo_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load Session.step State.fieldList
                    (fun s => (Session.infoFields s).filter (·.1 != "echo")) State.metadata
                    State.owned State.seen State.terminal State.scanner State.peers State.client?
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  -- a reading of a terminal that echoes lists no `echo`
  intro h
  obtain ⟨_, -, missing⟩ :=
    ((h (fun _ => none) (fun _ => none) (fun _ _ found => found) (fun _ => some true)
            (fun _ => some true) (fun _ _ found => found) (fun _ sent => sent)
            fun _ _ _ => rfl).2.2.2.2.2.2.1
        (.boot (Vt.Vt.init 1 1) [] []) [] (State.boot (Vt.Vt.init 1 1) [] []) rfl).2.2.2.2.1 0
      { nowMs := 0, wallS := 0, login := false, foreground := none, echo := some true } true rfl rfl
  simp at missing

theorem fields_from_owners_rejects_no_echo :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.omits "echo" Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_no_echo_parts

private theorem fields_from_owners_rejects_unobserved_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load
                    (Session.unobserved Session.step) State.fieldList Session.infoFields
                    State.metadata State.owned State.seen State.terminal State.scanner State.peers
                    State.client? Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho
                    setEcho received := by
  -- a reading of the world leaves what the program owns unread
  intro h
  have kept :=
    (((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.1 (.boot (Vt.Vt.init 1 1) [] []) []
            (State.boot (Vt.Vt.init 1 1) [] []) rfl).2.2.2.2.2
          (.observed { nowMs := 0, wallS := 0, login := false, foreground := none })).2.2.1
      _ rfl
  have := congrArg Owned.observed kept
  revert this
  decide

theorem fields_from_owners_rejects_unobserved :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.unobserved Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_unobserved_parts

private theorem fields_from_owners_rejects_unnotified_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load
                    (Session.unnotified Session.step) State.fieldList Session.infoFields
                    State.metadata State.owned State.seen State.terminal State.scanner State.peers
                    State.client? Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho
                    setEcho received := by
  -- a notification `READY=1` leaves the program unready
  intro h
  have kept :=
    (((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.1 (.boot (Vt.Vt.init 1 1) [] []) []
            (State.boot (Vt.Vt.init 1 1) [] []) rfl).2.2.2.2.2
          (.notified [0x52, 0x45, 0x41, 0x44, 0x59, 0x3D, 0x31])).2.2.2.1
      _ rfl
  have := congrArg Owned.ready kept
  revert this
  decide

theorem fields_from_owners_rejects_unnotified :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.unnotified Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_unnotified_parts

private theorem fields_from_owners_rejects_peek_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load (Session.peeks Session.step)
                    State.fieldList Session.infoFields State.metadata State.owned State.seen
                    State.terminal State.scanner State.peers State.client? Mediation.feed
                    Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- a capture from a connection not yet attached, after a bell, leaves the session asking
  intro h
  have looked :=
    (((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.1 (.boot (Vt.Vt.init 1 1) [] [])
            [.connected 0, .ptyOut [0x07]] _ (Session.reach_boot _ _ _ _ _ _ _)).2.2.2.2.2
          (.msg 0 .screen)).2.2.2.2.2.1 0 .screen { id := 0 } rfl rfl rfl trivial
  have := congrArg Owned.asks looked
  revert this
  decide +kernel

theorem fields_from_owners_rejects_peek :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.peeks Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_peek_parts

private theorem fields_from_owners_rejects_noted_capture_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load
                    (Session.notes (fun _ ev => ev.captures) Session.captureNotice Session.step)
                    State.fieldList Session.infoFields State.metadata State.owned State.seen
                    State.terminal State.scanner State.peers State.client? Mediation.feed
                    Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- a capture from a connection not yet attached writes a line nobody sees
  intro h
  have looked :=
    (((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.1 (.boot (Vt.Vt.init 20 1) [] [])
            [.connected 0] _ (Session.reach_boot _ _ _ _ _ _ _)).2.2.2.2.2
          (.msg 0 .screen)).2.2.2.2.2.2.2.2.1 0 .screen { id := 0 } rfl rfl rfl trivial
  revert looked
  decide +kernel

theorem fields_from_owners_rejects_noted_capture :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.notesCapture Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_noted_capture_parts

private theorem fields_from_owners_rejects_rung_on_close_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load
                    (Session.notes (fun s ev => ev.leaves (State.client? s)) [0x07] Session.step)
                    State.fieldList Session.infoFields State.metadata State.owned State.seen
                    State.terminal State.scanner State.peers State.client? Mediation.feed
                    Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- a connection's close, no signal of the program's, makes the session ask
  intro h
  have kept :=
    (((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.1 (.boot (Vt.Vt.init 1 1) [] [])
            [.connected 0] _ (Session.reach_boot _ _ _ _ _ _ _)).2.2.2.2.2
          (.closed 0)).2.2.2.2.2.2.1 (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ h => by cases h)
  have := congrArg Owned.asks kept
  revert this
  decide +kernel

theorem fields_from_owners_rejects_rung_on_close :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.ringsOnClose Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_rung_on_close_parts

private theorem fields_from_owners_rejects_starting_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli
                    (fun vt fields metadata =>
                      (Session.step (State.boot vt fields metadata)
                          (.notified Session.startingNote)).1)
                    Handoff.load Session.step State.fieldList Session.infoFields State.metadata
                    State.owned State.seen State.terminal State.scanner State.peers State.client?
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  -- a program that sent nothing has no status, though the wrong boot says `starting`
  intro h
  have said :=
    ((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.2.1 (Vt.Vt.init 1 1) [] [] [] [] (by simp) rfl).2
  revert said
  decide

theorem fields_from_owners_rejects_starting :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.saysStarting Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_starting_parts

private theorem fields_from_owners_rejects_dropped_metadata_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load Session.step
                    State.fieldList Session.infoFields (fun _ => []) State.owned State.seen
                    State.terminal State.scanner State.peers State.client? Mediation.feed
                    Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- a boot with a name holds no metadata
  intro h
  cases (App.FieldsFromOwners.quiet h).2.2.2.2.2.2.2.2.2.1 (Vt.Vt.init 1 1) [] [("name", "a")]

theorem fields_from_owners_rejects_dropped_metadata :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.dropsMetadata Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_dropped_metadata_parts

private theorem fields_from_owners_rejects_fields_first_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load Session.step State.fieldList
                    (fun s => State.fieldList s ++ Session.infoFields s) State.metadata State.owned
                    State.seen State.terminal State.scanner State.peers State.client? Mediation.feed
                    Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- a boot with a description and a name lists the description first
  intro h
  obtain ⟨rest, first, -⟩ :=
    ((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.2.2.2.2.1
        (.boot (Vt.Vt.init 1 1) [("description", "d")] [("name", "a")]) [] _
        (Session.reach_boot _ _ _ _ _ _ _)).1
  have := congrArg List.head? first
  simp only [Session.trace, (Session.boot_observed _ _ _).2.2.2.2.1] at this
  rw [show State.metadata (State.boot (Vt.Vt.init 1 1) [("description", "d")] [("name", "a")]) =
      [("name", "a")] from rfl] at this
  simp [recordField, maxFields] at this

theorem fields_from_owners_rejects_fields_first :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.fieldsFirst Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_fields_first_parts

private theorem fields_from_owners_rejects_hidden_metadata_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load Session.step State.fieldList
                    Session.infoFields
                    (fun s => if seenBy (State.peers s) then [] else State.metadata s) State.owned
                    State.seen State.terminal State.scanner State.peers State.client? Mediation.feed
                    Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  -- an attach to a session with a name changes its metadata
  intro h
  have kept :=
    ((App.FieldsFromOwners.quiet h).2.2.2.2.2.2.2.2.2.2.1
        (.boot (Vt.Vt.init 1 1) [] [("name", "a")]) [.connected 0] _
        (Session.reach_boot _ _ _ _ _ _ _)).2 (.msg 0 (.attach .writable 1 1))
  revert kept
  decide +kernel

theorem fields_from_owners_rejects_hidden_metadata :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.hidesMetadata Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_hidden_metadata_parts

private theorem fields_from_owners_rejects_no_owners_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners (App.Cli.noOwners App.cli) State.boot Handoff.load
                    Session.step State.fieldList Session.infoFields State.metadata State.owned
                    State.seen State.terminal State.scanner State.peers State.client?
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg
                    reportedEcho setEcho received := by
  -- a table that gives every field to linger is not the spec's, which gives the user the name
  intro h
  have table :
      App.cli.fields.map (fun f => { f with owner := .linger, role := "" }) = App.Fields.table :=
    (App.FieldsFromOwners.quiet h).2.2.2.2.2.2.2.2.2.2.2
  rw [App.cli_fields] at table
  revert table
  decide

theorem fields_from_owners_rejects_no_owners :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of (App.Cli.noOwners App.cli) Session.impl Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_no_owners_parts

private theorem fields_from_owners_rejects_status_untold_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load
                    (Session.infoAt
                      (fun (s : State) => (Session.step s (.notified Session.clearStatus)).1)
                      Session.step)
                    State.fieldList
                    (fun (s : State) =>
                      Session.infoFields (Session.step s (.notified Session.clearStatus)).1)
                    State.metadata State.owned State.seen State.terminal State.scanner State.peers
                    State.client? Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho
                    setEcho received := by
  -- a program that gives the status text `x` has its record give none
  intro h
  obtain ⟨⟨rest, info, texts⟩, -⟩ :=
    (App.FieldsFromOwners.quiet h).2.2.2.2.2.2.2.2.2.2.1 (.boot (Vt.Vt.init 1 1) [] [])
      [.notified (Notify.statusKey ++ [0x3D, 0x78])]
      (Session.step (State.boot (Vt.Vt.init 1 1) [] [])
          (.notified (Notify.statusKey ++ [0x3D, 0x78]))).1
      rfl
  generalize hs :
    (Session.step (State.boot (Vt.Vt.init 1 1) [] [])
        (.notified (Notify.statusKey ++ [0x3D, 0x78]))).1 = s at info texts
  simp only [Session.step_clearStatus] at info
  obtain ⟨rest', info', texts'⟩ := App.Fields.infoFields_texts { s with status := some [] }
  have same : rest' = rest := by
    rw [info'] at info
    exact List.append_cancel_left info
  subst same
  have status : (State.owned s).status = some [0x78] := by
    rw [← hs]
    show
      (Notify.status [Notify.statusKey ++ [0x3D, 0x78]]).or
          (State.boot (Vt.Vt.init 1 1) [] []).status =
        some [0x78]
    rw [show Notify.status [Notify.statusKey ++ [0x3D, 0x78]] = some [0x78] by decide]
    rfl
  rw [texts', Session.Owned.texts, Session.Owned.texts] at texts
  have cleared : (State.owned { s with status := some [] }).status = some [] := rfl
  rw [cleared, status] at texts
  have empty : (some ([] : List UInt8)).bind Session.noticeText = some "" := by decide
  have x : (some ([0x78] : List UInt8)).bind Session.noticeText = some "x" := by decide
  rw [empty, x] at texts
  have := List.append_cancel_left texts
  simp at this

theorem fields_from_owners_rejects_status_untold :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.statusUntold Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_status_untold_parts

/-- Of entries whose texts are scrubbed, those under the keys of the program's texts are the
scrubbed entries of those under them. -/
private theorem filter_scrubbed (l : List (String × String)) :
    (l.map fun kv =>
          if Session.Owned.textKeys.contains kv.1 then
            (kv.1, String.ofList (kv.2.toList.map Terminal.Render.scrub))
          else kv).filter
        (fun kv => Session.Owned.textKeys.contains kv.1) =
      (l.filter fun kv => Session.Owned.textKeys.contains kv.1).map fun kv =>
        (kv.1, String.ofList (kv.2.toList.map Terminal.Render.scrub)) := by
  induction l with
  | nil => rfl
  | cons kv l ih =>
    by_cases text : Session.Owned.textKeys.contains kv.1 = true
    · simp only [List.map_cons, text, ite_true, List.filter_cons, ih]
    · simp only [Bool.not_eq_true] at text
      simp only [List.map_cons, text, List.filter_cons, ite_false, ih, Bool.false_eq_true]

private theorem fields_from_owners_rejects_texts_scrubbed_parts :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners App.cli State.boot Handoff.load Session.step State.fieldList
                    (fun (s : State) =>
                      State.metadata s ++
                        ((Session.infoFields s).drop (State.metadata s).length).map fun kv =>
                          if Session.Owned.textKeys.contains kv.1 then
                            (kv.1, String.ofList (kv.2.toList.map Terminal.Render.scrub))
                          else kv)
                    State.metadata State.owned State.seen State.terminal State.scanner State.peers
                    State.client? Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho
                    setEcho received := by
  -- a status text that holds a start-of-heading is given as U+FFFD, which the program never sent
  intro h
  obtain ⟨⟨rest, info, texts⟩, -⟩ :=
    (App.FieldsFromOwners.quiet h).2.2.2.2.2.2.2.2.2.2.1 (.boot (Vt.Vt.init 1 1) [] [])
      [.notified (Notify.statusKey ++ [0x3D, 0x01])]
      (Session.step (State.boot (Vt.Vt.init 1 1) [] [])
          (.notified (Notify.statusKey ++ [0x3D, 0x01]))).1
      rfl
  generalize hs :
    (Session.step (State.boot (Vt.Vt.init 1 1) [] [])
        (.notified (Notify.statusKey ++ [0x3D, 0x01]))).1 = s at info texts
  obtain ⟨tail, info', texts'⟩ := App.Fields.infoFields_texts s
  have same :
      rest =
        tail.map fun kv =>
          if Session.Owned.textKeys.contains kv.1 then
            (kv.1, String.ofList (kv.2.toList.map Terminal.Render.scrub))
          else kv := by
    simp only [State.metadata] at info
    rw [info'] at info
    simp only [List.drop_left] at info
    exact (List.append_cancel_left info).symm
  subst same
  rw [filter_scrubbed, texts'] at texts
  have status : (State.owned s).status = some [0x01] := by
    rw [← hs]
    show
      (Notify.status [Notify.statusKey ++ [0x3D, 0x01]]).or
          (State.boot (Vt.Vt.init 1 1) [] []).status =
        some [0x01]
    rw [show Notify.status [Notify.statusKey ++ [0x3D, 0x01]] = some [0x01] by decide]
    rfl
  rw [Session.Owned.texts, status] at texts
  have soh : (some ([0x01] : List UInt8)).bind Session.noticeText = some "\x01" := by decide
  rw [soh] at texts
  simp only [List.map_append] at texts
  have := (List.append_inj texts (by simp)).2
  revert this
  decide

theorem fields_from_owners_rejects_texts_scrubbed :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground), Pty.Foreground reportedFg seenFg → ∀ (reportedEcho setEcho : UInt32 → Option Bool), Pty.Echo reportedEcho setEcho → ∀ (received : Nat → List (List UInt8) → List (List UInt8)), Os.Dgram.Whole received → App.FieldsFromOwners.of App.cli (Session.Machine.textsScrubbed Session.impl) Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received :=
  fields_from_owners_rejects_texts_scrubbed_parts

theorem writers_only :
    WritersOnly.of Session.impl Vt.Vt.getModes Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.init
      Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable :=
  Session.writers_only_holds Handoff.load (fun _ _ _ loaded => (Handoff.load_valid loaded).2.2.1)
    (fun _ _ _ h => Handoff.load_unended h)
    (fun _ _ _ loaded => (Handoff.load_valid loaded).2.2.2.1)

theorem writers_only_rejects_kept :
    ¬WritersOnly.of (Session.Machine.keepsInput Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  intro h
  have shown :=
    congrArg (Option.map Vt.Vt.cursorPos)
      (h (.boot (Vt.Vt.init 10 1) [] []) [] (.connected 0) 0 (.input [0x41])).2.2.1
  revert shown
  decide +kernel

theorem writers_only_rejects_watched :
    ¬WritersOnly.of (Session.Machine.watcherSizes Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  intro h
  exact
    absurd (h (.boot (Vt.Vt.init 1 1) [] []) [] (.connected 0) 0 (.resize 5 5)).1
      (by decide +kernel)

theorem writers_only_rejects_unsized :
    ¬WritersOnly.of (Session.Machine.without Effect.resizes Session.impl) Vt.Vt.getModes
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable := by
  intro h
  exact
    absurd
      (h (.boot (Vt.Vt.init 1 1) [] []) [.connected 1] (.msg 1 (.attach .writable 20 5)) 2
          .info).1
      (by decide +kernel)

theorem writers_only_rejects_moded :
    ¬WritersOnly.of (Session.Machine.watchesUnsized Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  intro h
  exact
    absurd
      (h (.boot (Vt.Vt.init 1 1) [] []) [.connected 1, .msg 1 (.attach .writable 0 0)]
          (.connected 2) 1 (.input [0x41])).1
      (by decide +kernel)

theorem writers_only_rejects_silent :
    ¬WritersOnly.of (Session.Machine.without Effect.refuses Session.impl) Vt.Vt.getModes
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable := by
  intro h
  exact
    absurd (h (.boot (Vt.Vt.init 1 1) [] []) [.connected 1] (.connected 2) 1 (.unknown 200 [])).1
      (by decide +kernel)

theorem writers_only_rejects_stopped_on_malformed :
    ¬WritersOnly.of (Session.Machine.stopsOnMalformed Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  intro h
  exact absurd (h (.boot (Vt.Vt.init 1 1) [] []) [] (.connected 0) 0 .info).1 (by decide +kernel)

theorem writers_only_rejects_all_writable :
    ¬WritersOnly.of (Session.Machine.writesAll Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  intro h
  have all :=
    (h (.boot (Vt.Vt.init 1 1) [] []) [.connected 1] (.msg 1 (.attach .readOnly 2 2)) 1 .info).1
  rw [Session.reach_boot, Option.all_some] at all
  simp only [Bool.and_eq_true] at all
  have := congrArg (Option.map Rights.mode) (beq_iff_eq.mp all.1.1.1.2)
  revert this
  decide +kernel

theorem writers_only_rejects_pty_only :
    ¬WritersOnly.of (Session.Machine.resizesPtyOnly Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  intro h
  have live :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize)
      (quiesce := Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 1 1
  exact
    absurd
      ((h (.boot (Vt.Vt.init 1 1) [] []) [.connected 1, .msg 1 (.attach .writable 2 2)]
          (.msg 1 (.resize 3 3)) 2 .info).2.1 live)
      (by decide +kernel)

theorem writers_only_rejects_noted_unknown :
    ¬WritersOnly.of (Session.Machine.notesUnknown Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  intro h
  have shown :=
    congrArg (Option.map Vt.Vt.cursorPos)
      (h (.boot (Vt.Vt.init 20 1) [] []) [.connected 1] (.connected 2) 1 (.unknown 200 [])).2.2.1
  revert shown
  decide +kernel

theorem writers_only_rejects_noted_close :
    ¬WritersOnly.of (Session.Machine.notesClose Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  intro h
  have shown :=
    congrArg (Option.map Vt.Vt.cursorPos)
      (h (.boot (Vt.Vt.init 20 1) [] []) [.connected 1] (.connected 2) 1 .info).2.2.2.1
  revert shown
  decide +kernel

theorem writers_only_rejects_deaf_detach :
    ¬WritersOnly.of (Session.Machine.detachDeaf Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  intro h
  have answered :=
    ((h (.boot (Vt.Vt.init 1 1) [] []) [.connected 1] (.connected 2) 1 .info).2.2.2.2 _ rfl
        { id := 1 } rfl rfl).1
  revert answered
  decide +kernel

theorem writers_only_rejects_tick_save :
    ¬WritersOnly.of (Session.Machine.tickSaves Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  intro h
  have saved :=
    ((h (.boot (Vt.Vt.init 1 1) [] []) [.connected 1, .msg 1 (.attach .writable 2 2)]
          (.connected 2) 1 .info).2.2.2.2 _ rfl
        { id := 1, cols := 2, rows := 2, attached := true, seq := 1 } rfl rfl).1
  revert saved
  decide +kernel

theorem writers_only_rejects_deaf_upgrade :
    ¬WritersOnly.of (Session.Machine.upgradeDeaf Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  intro h
  have asked :=
    ((h (.boot (Vt.Vt.init 1 1) [] []) [.connected 1] (.connected 2) 1 .info).2.2.2.2 _ rfl
        { id := 1 } rfl rfl).2 rfl rfl []
  revert asked
  decide +kernel

theorem writers_only_rejects_typing_unsized :
    ¬WritersOnly.of (Session.Machine.typingUnsized Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  intro h
  exact
    absurd
      (h (.boot (Vt.Vt.init 1 1) [] [])
          [.connected 1, .msg 1 (.attach .writable 2 2), .connected 2,
            .msg 2 (.attach .writable 3 3)]
          (.msg 1 (.input [0x41])) 1 .info).1
      (by decide +kernel)

theorem writers_only_rejects_owner_only :
    ¬WritersOnly.of (Session.Machine.resizesOwnerOnly Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  intro h
  exact
    absurd
      (h (.boot (Vt.Vt.init 1 1) [] [])
          [.connected 1, .msg 1 (.attach .writable 2 2), .connected 2,
            .msg 2 (.attach .writable 3 3)]
          (.msg 1 (.resize 4 4)) 1 .info).1
      (by decide +kernel)

theorem writers_only_rejects_size_kept :
    ¬WritersOnly.of (Session.Machine.sizeKept Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  intro h
  exact
    absurd
      (h (.boot (Vt.Vt.init 1 1) [] [])
          [.connected 1, .msg 1 (.attach .writable 2 2), .connected 2,
            .msg 2 (.attach .writable 3 3)]
          (.closed 2) 1 .info).1
      (by decide +kernel)

theorem writers_only_rejects_heir_first :
    ¬WritersOnly.of (Session.Machine.heirFirst Vt.Vt.colCount Vt.Vt.rowCount Session.impl)
        Vt.Vt.getModes Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
        Vt.Vt.quiesce Vt.Vt.Decodable := by
  intro h
  exact
    absurd
      (h (.boot (Vt.Vt.init 1 1) [] [])
          [.connected 1, .msg 1 (.attach .writable 2 2), .connected 2,
            .msg 2 (.attach .writable 3 3), .connected 3, .msg 3 (.attach .writable 4 4)]
          (.closed 3) 1 .info).1
      (by decide +kernel)

theorem input_unrecorded : InputUnrecorded.of Session.impl :=
  Session.input_unrecorded_holds Handoff.load

private theorem input_unrecorded_rejects_kept_parts :
    ¬((∀ s : State,
          State.peers (State.unheld s) = (State.peers s).map Peer.unheld ∧
            ((State.peers s).all (·.held.isEmpty) = true → State.unheld s = s)) ∧
        (∀ s s' : State,
            State.unheld s = State.unheld s' →
              (State.peers s).map (·.held) = (State.peers s').map (·.held) → s = s') ∧
        ∀ (o : Origin Vt.Vt) (evs evs' : List Event),
          Typed evs evs' →
            (Session.reach State.boot Handoff.load (Session.keepsInput Session.step) o evs).map
                  State.unheld =
                (Session.reach State.boot Handoff.load (Session.keepsInput Session.step) o
                    evs').map
                  State.unheld ∧
              (o.start State.boot Handoff.load).map
                  (fun s =>
                    (Session.trace (Session.keepsInput Session.step) s evs).2.map Effect.blind) =
                (o.start State.boot Handoff.load).map
                  (fun s =>
                    (Session.trace (Session.keepsInput Session.step) s evs').2.map
                      Effect.blind)) := by
  intro h
  have fits : ∀ bytes : List UInt8, bytes.length ≤ 2 → (Wire.Msg.input bytes).Fits := by
    intro bytes hb
    simp only [Wire.Msg.Fits]
    exact Nat.le_trans hb (by decide)
  have typed :
    Typed [.connected 0, .msg 0 (.input [0x41])] [.connected 0, .msg 0 (.input [0x41, 0x41])] :=
    .same _ (.msg 0 _ _ (fits [0x41] (by decide)) (fits [0x41, 0x41] (by decide)) rfl
      (fun _ _ _ => rfl) .nil)
  have same := (h.2.2 (.boot (Vt.Vt.init 10 1) [] []) _ _ typed).1
  simp only [Session.reach_boot, Option.map_some, Option.some.injEq] at same
  have shown := congrArg (fun s => s.terminal.cursorPos) same
  simp only [Session.State.terminal_unheld] at shown
  rw [Session.keepsInput_terminal, Session.keepsInput_terminal] at shown
  revert shown
  decide +kernel

theorem input_unrecorded_rejects_kept :
    ¬InputUnrecorded.of (Session.Machine.keepsInput Session.impl) :=
  input_unrecorded_rejects_kept_parts

theorem input_unrecorded_rejects_echoed :
    ¬InputUnrecorded.of (Session.Machine.echoesInput Session.impl) := by
  intro h
  have fits : ∀ bytes : List UInt8, bytes.length ≤ 2 → (Wire.Msg.input bytes).Fits := by
    intro bytes hb
    simp only [Wire.Msg.Fits]
    exact Nat.le_trans hb (by decide)
  have typed :
    Typed [.connected 0, .msg 0 (.input [0x41])] [.connected 0, .msg 0 (.input [0x41, 0x41])] :=
    .same _
      (.msg 0 _ _ (fits [0x41] (by decide)) (fits [0x41, 0x41] (by decide)) rfl (fun _ _ _ => rfl)
        .nil)
  have sent :=
    congrArg
      (Option.map
        (List.map fun e : Effect Replay.Plan =>
          match e with
          | .send _ (.output bytes) => some bytes
          | _ => none))
      (h.2.2 (.boot (Vt.Vt.init 1 1) [] []) _ _ typed).2
  revert sent
  decide +kernel

end Linger
