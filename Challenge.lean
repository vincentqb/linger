module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.Session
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

def Linger.App.cli : App.Cli := sorry

def Linger.App.client : App.Client.Policy Vt.Vt := sorry

def Linger.App.Serve.json : Serve.Json := sorry

def Linger.App.Serve.State : Type := sorry

def Linger.App.Serve.State.init : App.Serve.State := sorry

def Linger.App.Serve.State.phase : App.Serve.State → Serve.Phase := sorry

def Linger.App.Serve.step :
    App.Serve.State → Serve.Event → App.Serve.State × List Serve.Effect := sorry

def Linger.App.Serve.State.subscription : App.Serve.State → Option Serve.Id := sorry

def Linger.App.Serve.State.told : App.Serve.State → Option (List Serve.Record) := sorry

def Linger.App.Serve.State.latest : App.Serve.State → Option (List Serve.Record) := sorry

def Linger.App.Serve.screen : Serve.Screener Vt.Vt := sorry

def Linger.App.Serve.State.watching : App.Serve.State → Serve.Id → Option Serve.Watch := sorry

def Linger.App.Serve.State.client : App.Serve.State → String := sorry

def Linger.App.Serve.peer : Serve.Table.Peer.Machine := sorry

def Linger.App.Serve.remote : Serve.RemoteClient := sorry

def Linger.Target.impl : Target.Targets := sorry

def Linger.Os.env : Os.Env.Policy := sorry

def Linger.Display.status : Display.Statuses := sorry

def Linger.Display.listing : Display.Listings := sorry

def Linger.Session.impl : Session.Machine Vt.Vt Replay.Plan := sorry

def Linger.Session.process : Session.Process := sorry

def Linger.Session.wire : Wire.Codec := sorry

def Linger.Session.drive : Session.Driver := sorry

def Linger.Session.store : Checkpoint.Store Vt.Vt := sorry

def Linger.Session.names : Names.Directory := sorry

def Linger.Session.queue : Buf.Queue := sorry

def Linger.Selector.impl : Selector.Machine := sorry

def Linger.Import.impl : Import.Importer Vt.Vt := sorry

namespace Linger

theorem clients_see_screen :
    ClientsSeeScreen.of Session.impl Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.resize Mediation.feed
      Mediation.finish Replay.start Session.wire.feed := by
  sorry

@[kills clients_see_screen]
theorem clients_see_screen_rejects_blank :
    ¬ClientsSeeScreen.of (Session.Machine.without Effect.replays Session.impl) Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish Replay.start
        Session.wire.feed := by
  sorry

@[kills clients_see_screen]
theorem clients_see_screen_rejects_drop :
    ¬ClientsSeeScreen.of (Session.Machine.without Effect.rendered Session.impl) Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish Replay.start
        Session.wire.feed := by
  sorry

theorem screen_is_output :
    ScreenIsOutput.of Session.impl Vt.Vt.feed Vt.Vt.resize Mediation.feed := by sorry

@[kills screen_is_output]
theorem screen_is_output_rejects_muted :
    ¬ScreenIsOutput.of (Session.Machine.mutesScreen Session.impl) Vt.Vt.feed Vt.Vt.resize
        Mediation.feed := by
  sorry

theorem program_hears_exactly :
    HearsExactly.of Session.impl Vt.Vt.getModes Mediation.feed Session.wire.feed := by sorry

@[kills program_hears_exactly]
theorem program_hears_exactly_rejects_raw :
    ¬HearsExactly.of (Session.Machine.forwardsRaw Session.impl) Vt.Vt.getModes Mediation.feed
        Session.wire.feed := by
  sorry

@[kills program_hears_exactly]
theorem program_hears_exactly_rejects_unanswered :
    ¬HearsExactly.of (Session.Machine.unanswering Session.impl) Vt.Vt.getModes Mediation.feed
        Session.wire.feed := by
  sorry

theorem queue_exact (reads : Pty.Mode → ByteArray → ByteArray) (delivers : Pty.Delivers reads) :
    Buf.QueueExact Session.queue reads := by sorry

@[kills queue_exact]
theorem queue_exact_rejects_prefix :
    ¬∀ (reads : Pty.Mode → ByteArray → ByteArray),
        Pty.Delivers reads → Buf.QueueExact (Buf.Queue.keepsPrefix Session.queue) reads := by
  sorry

@[kills queue_exact]
theorem queue_exact_rejects_refusing :
    ¬∀ (reads : Pty.Mode → ByteArray → ByteArray),
        Pty.Delivers reads → Buf.QueueExact (Buf.Queue.refusesAll Session.queue) reads := by
  sorry

@[kills queue_exact]
theorem queue_exact_rejects_uncut :
    ¬∀ (reads : Pty.Mode → ByteArray → ByteArray),
        Pty.Delivers reads → Buf.QueueExact (Buf.Queue.uncut Session.queue) reads := by
  sorry

theorem fields_from_owners (reportedFg seenFg : UInt32 → Option Foreground)
    (foreground : Pty.Foreground reportedFg seenFg) (reportedEcho setEcho : UInt32 → Option Bool)
    (echo : Pty.Echo reportedEcho setEcho) (received : Nat → List (List UInt8) → List (List UInt8))
    (whole : Os.Dgram.Whole received) :
    App.FieldsFromOwners.of App.cli Session.impl Session.wire.feed Mediation.feed Vt.Vt.windowTitle
      reportedFg seenFg reportedEcho setEcho received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_named_twice :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of (App.Cli.namedTwice App.cli) Session.impl
                    Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg
                    reportedEcho setEcho received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_reset :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.resets Session.impl)
                    Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg
                    reportedEcho setEcho received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_reboot :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli
                    (Session.Machine.reboots (Vt.Vt.init 1 1) Session.impl) Session.wire.feed
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_rung :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.rings Session.impl)
                    Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg
                    reportedEcho setEcho received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_output :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.outputNotifies Session.impl)
                    Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg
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
                  App.FieldsFromOwners.of App.cli (Session.Machine.forgetsProgress Session.impl)
                    Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg
                    reportedEcho setEcho received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_rewritten :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli
                    (Session.Machine.rewritten Session.process Session.impl) Session.wire.feed
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_unreported :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.unreported Session.impl)
                    Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg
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
                  App.FieldsFromOwners.of App.cli (Session.Machine.counted Session.impl)
                    Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg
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
                  App.FieldsFromOwners.of App.cli (Session.Machine.windowed Session.impl)
                    Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg
                    reportedEcho setEcho received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_error_working :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.errorWorks Session.impl)
                    Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg
                    reportedEcho setEcho received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_pause_working :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.pauseWorks Session.impl)
                    Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg
                    reportedEcho setEcho received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_any_output :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.anyOutput Session.impl)
                    Session.wire.feed Mediation.feed Vt.Vt.windowTitle reportedFg seenFg
                    reportedEcho setEcho received := by
  sorry

theorem writers_only (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat)
    (chunk : List UInt8) :
    (Session.impl.reach o pre).all
          (fun s =>
            (!Rights.inert (Session.impl.client? s id) ||
                (Session.impl.step s (.bytes id chunk)).2.all (Effect.only id)) &&
              (Session.impl.client? s id).all
                (fun c =>
                  !Unknown.only Session.wire.feed c chunk ||
                    (Session.impl.step s (.bytes id chunk)).2 ==
                      Unknown.refusals Session.wire.feed c id chunk) &&
              (Session.impl.client? (Session.impl.step s ev).1 id).map Rights.of ==
                Rights.after Session.wire.feed (Session.impl.client? s)
                  (Session.impl.roster s).length ev id &&
              (Session.impl.step s ev).2.filterMap Effect.ptySize ==
                Size.owed Session.wire.feed (Session.impl.client? s) (Session.impl.roster s)
                  ((Session.impl.terminal s).colCount, (Session.impl.terminal s).rowCount) ev &&
              ((Session.impl.terminal (Session.impl.step s (.bytes id chunk)).1).colCount,
                  (Session.impl.terminal (Session.impl.step s (.bytes id chunk)).1).rowCount) ==
                Size.after Session.wire.feed (Session.impl.client? s) (Session.impl.roster s)
                  ((Session.impl.terminal s).colCount, (Session.impl.terminal s).rowCount)
                  (.bytes id chunk)) =
        true ∧
      (Session.impl.reach o (pre ++ [.bytes id chunk])).map Session.impl.terminal =
        (Session.impl.reach o pre).map
          (fun s =>
            bif
                Rights.inert (Session.impl.client? s id) ||
                  (Session.impl.client? s id).any (Unknown.only Session.wire.feed · chunk) then
              Session.impl.terminal s
            else Session.impl.terminal (Session.impl.step s (.bytes id chunk)).1) := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_kept :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8),
        ((Session.Machine.keepsInput Session.impl).reach o pre).all
              (fun s =>
                (!Rights.inert ((Session.Machine.keepsInput Session.impl).client? s id) ||
                    ((Session.Machine.keepsInput Session.impl).step s (.bytes id chunk)).2.all
                      (Effect.only id)) &&
                  ((Session.Machine.keepsInput Session.impl).client? s id).all
                    (fun c =>
                      !Unknown.only Session.wire.feed c chunk ||
                        ((Session.Machine.keepsInput Session.impl).step s (.bytes id chunk)).2 ==
                          Unknown.refusals Session.wire.feed c id chunk) &&
                  ((Session.Machine.keepsInput Session.impl).client?
                          ((Session.Machine.keepsInput Session.impl).step s ev).1 id).map
                      Rights.of ==
                    Rights.after Session.wire.feed
                      ((Session.Machine.keepsInput Session.impl).client? s)
                      ((Session.Machine.keepsInput Session.impl).roster s).length ev id &&
                  ((Session.Machine.keepsInput Session.impl).step s ev).2.filterMap
                      Effect.ptySize ==
                    Size.owed Session.wire.feed
                      ((Session.Machine.keepsInput Session.impl).client? s)
                      ((Session.Machine.keepsInput Session.impl).roster s)
                      (((Session.Machine.keepsInput Session.impl).terminal s).colCount,
                        ((Session.Machine.keepsInput Session.impl).terminal s).rowCount)
                      ev &&
                  (((Session.Machine.keepsInput Session.impl).terminal
                          ((Session.Machine.keepsInput Session.impl).step s
                              (.bytes id chunk)).1).colCount,
                      ((Session.Machine.keepsInput Session.impl).terminal
                          ((Session.Machine.keepsInput Session.impl).step s
                              (.bytes id chunk)).1).rowCount) ==
                    Size.after Session.wire.feed
                      ((Session.Machine.keepsInput Session.impl).client? s)
                      ((Session.Machine.keepsInput Session.impl).roster s)
                      (((Session.Machine.keepsInput Session.impl).terminal s).colCount,
                        ((Session.Machine.keepsInput Session.impl).terminal s).rowCount)
                      (.bytes id chunk)) =
            true ∧
          ((Session.Machine.keepsInput Session.impl).reach o (pre ++ [.bytes id chunk])).map
              (Session.Machine.keepsInput Session.impl).terminal =
            ((Session.Machine.keepsInput Session.impl).reach o pre).map
              (fun s =>
                bif
                    Rights.inert ((Session.Machine.keepsInput Session.impl).client? s id) ||
                      ((Session.Machine.keepsInput Session.impl).client? s id).any
                        (Unknown.only Session.wire.feed · chunk) then
                  (Session.Machine.keepsInput Session.impl).terminal s
                else
                  (Session.Machine.keepsInput Session.impl).terminal
                    ((Session.Machine.keepsInput Session.impl).step s (.bytes id chunk)).1) := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_watched :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8),
        ((Session.Machine.watcherSizes Session.wire.feed Session.impl).reach o pre).all
              (fun s =>
                (!Rights.inert
                        ((Session.Machine.watcherSizes Session.wire.feed Session.impl).client? s
                          id) ||
                    ((Session.Machine.watcherSizes Session.wire.feed Session.impl).step s
                          (.bytes id chunk)).2.all
                      (Effect.only id)) &&
                  ((Session.Machine.watcherSizes Session.wire.feed Session.impl).client? s id).all
                    (fun c =>
                      !Unknown.only Session.wire.feed c chunk ||
                        ((Session.Machine.watcherSizes Session.wire.feed Session.impl).step s
                              (.bytes id chunk)).2 ==
                          Unknown.refusals Session.wire.feed c id chunk) &&
                  ((Session.Machine.watcherSizes Session.wire.feed Session.impl).client?
                          ((Session.Machine.watcherSizes Session.wire.feed Session.impl).step s
                              ev).1
                          id).map
                      Rights.of ==
                    Rights.after Session.wire.feed
                      ((Session.Machine.watcherSizes Session.wire.feed Session.impl).client? s)
                      ((Session.Machine.watcherSizes Session.wire.feed Session.impl).roster
                          s).length
                      ev id &&
                  ((Session.Machine.watcherSizes Session.wire.feed Session.impl).step s
                          ev).2.filterMap
                      Effect.ptySize ==
                    Size.owed Session.wire.feed
                      ((Session.Machine.watcherSizes Session.wire.feed Session.impl).client? s)
                      ((Session.Machine.watcherSizes Session.wire.feed Session.impl).roster s)
                      (((Session.Machine.watcherSizes Session.wire.feed Session.impl).terminal
                            s).colCount,
                        ((Session.Machine.watcherSizes Session.wire.feed Session.impl).terminal
                            s).rowCount)
                      ev &&
                  (((Session.Machine.watcherSizes Session.wire.feed Session.impl).terminal
                          ((Session.Machine.watcherSizes Session.wire.feed Session.impl).step s
                              (.bytes id chunk)).1).colCount,
                      ((Session.Machine.watcherSizes Session.wire.feed Session.impl).terminal
                          ((Session.Machine.watcherSizes Session.wire.feed Session.impl).step s
                              (.bytes id chunk)).1).rowCount) ==
                    Size.after Session.wire.feed
                      ((Session.Machine.watcherSizes Session.wire.feed Session.impl).client? s)
                      ((Session.Machine.watcherSizes Session.wire.feed Session.impl).roster s)
                      (((Session.Machine.watcherSizes Session.wire.feed Session.impl).terminal
                            s).colCount,
                        ((Session.Machine.watcherSizes Session.wire.feed Session.impl).terminal
                            s).rowCount)
                      (.bytes id chunk)) =
            true ∧
          ((Session.Machine.watcherSizes Session.wire.feed Session.impl).reach o
                  (pre ++ [.bytes id chunk])).map
              (Session.Machine.watcherSizes Session.wire.feed Session.impl).terminal =
            ((Session.Machine.watcherSizes Session.wire.feed Session.impl).reach o pre).map
              (fun s =>
                bif
                    Rights.inert
                        ((Session.Machine.watcherSizes Session.wire.feed Session.impl).client? s
                          id) ||
                      ((Session.Machine.watcherSizes Session.wire.feed Session.impl).client? s
                            id).any
                        (Unknown.only Session.wire.feed · chunk) then
                  (Session.Machine.watcherSizes Session.wire.feed Session.impl).terminal s
                else
                  (Session.Machine.watcherSizes Session.wire.feed Session.impl).terminal
                    ((Session.Machine.watcherSizes Session.wire.feed Session.impl).step s
                        (.bytes id chunk)).1) := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_unsized :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8),
        ((Session.Machine.without Effect.resizes Session.impl).reach o pre).all
              (fun s =>
                (!Rights.inert
                        ((Session.Machine.without Effect.resizes Session.impl).client? s id) ||
                    ((Session.Machine.without Effect.resizes Session.impl).step s
                          (.bytes id chunk)).2.all
                      (Effect.only id)) &&
                  ((Session.Machine.without Effect.resizes Session.impl).client? s id).all
                    (fun c =>
                      !Unknown.only Session.wire.feed c chunk ||
                        ((Session.Machine.without Effect.resizes Session.impl).step s
                              (.bytes id chunk)).2 ==
                          Unknown.refusals Session.wire.feed c id chunk) &&
                  ((Session.Machine.without Effect.resizes Session.impl).client?
                          ((Session.Machine.without Effect.resizes Session.impl).step s ev).1
                          id).map
                      Rights.of ==
                    Rights.after Session.wire.feed
                      ((Session.Machine.without Effect.resizes Session.impl).client? s)
                      ((Session.Machine.without Effect.resizes Session.impl).roster s).length ev
                      id &&
                  ((Session.Machine.without Effect.resizes Session.impl).step s ev).2.filterMap
                      Effect.ptySize ==
                    Size.owed Session.wire.feed
                      ((Session.Machine.without Effect.resizes Session.impl).client? s)
                      ((Session.Machine.without Effect.resizes Session.impl).roster s)
                      (((Session.Machine.without Effect.resizes Session.impl).terminal s).colCount,
                        ((Session.Machine.without Effect.resizes Session.impl).terminal s).rowCount)
                      ev &&
                  (((Session.Machine.without Effect.resizes Session.impl).terminal
                          ((Session.Machine.without Effect.resizes Session.impl).step s
                              (.bytes id chunk)).1).colCount,
                      ((Session.Machine.without Effect.resizes Session.impl).terminal
                          ((Session.Machine.without Effect.resizes Session.impl).step s
                              (.bytes id chunk)).1).rowCount) ==
                    Size.after Session.wire.feed
                      ((Session.Machine.without Effect.resizes Session.impl).client? s)
                      ((Session.Machine.without Effect.resizes Session.impl).roster s)
                      (((Session.Machine.without Effect.resizes Session.impl).terminal s).colCount,
                        ((Session.Machine.without Effect.resizes Session.impl).terminal s).rowCount)
                      (.bytes id chunk)) =
            true ∧
          ((Session.Machine.without Effect.resizes Session.impl).reach o
                  (pre ++ [.bytes id chunk])).map
              (Session.Machine.without Effect.resizes Session.impl).terminal =
            ((Session.Machine.without Effect.resizes Session.impl).reach o pre).map
              (fun s =>
                bif
                    Rights.inert
                        ((Session.Machine.without Effect.resizes Session.impl).client? s id) ||
                      ((Session.Machine.without Effect.resizes Session.impl).client? s id).any
                        (Unknown.only Session.wire.feed · chunk) then
                  (Session.Machine.without Effect.resizes Session.impl).terminal s
                else
                  (Session.Machine.without Effect.resizes Session.impl).terminal
                    ((Session.Machine.without Effect.resizes Session.impl).step s
                        (.bytes id chunk)).1) := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_moded :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8),
        ((Session.Machine.watchesUnsized Session.impl).reach o pre).all
              (fun s =>
                (!Rights.inert ((Session.Machine.watchesUnsized Session.impl).client? s id) ||
                    ((Session.Machine.watchesUnsized Session.impl).step s (.bytes id chunk)).2.all
                      (Effect.only id)) &&
                  ((Session.Machine.watchesUnsized Session.impl).client? s id).all
                    (fun c =>
                      !Unknown.only Session.wire.feed c chunk ||
                        ((Session.Machine.watchesUnsized Session.impl).step s
                              (.bytes id chunk)).2 ==
                          Unknown.refusals Session.wire.feed c id chunk) &&
                  ((Session.Machine.watchesUnsized Session.impl).client?
                          ((Session.Machine.watchesUnsized Session.impl).step s ev).1 id).map
                      Rights.of ==
                    Rights.after Session.wire.feed
                      ((Session.Machine.watchesUnsized Session.impl).client? s)
                      ((Session.Machine.watchesUnsized Session.impl).roster s).length ev id &&
                  ((Session.Machine.watchesUnsized Session.impl).step s ev).2.filterMap
                      Effect.ptySize ==
                    Size.owed Session.wire.feed
                      ((Session.Machine.watchesUnsized Session.impl).client? s)
                      ((Session.Machine.watchesUnsized Session.impl).roster s)
                      (((Session.Machine.watchesUnsized Session.impl).terminal s).colCount,
                        ((Session.Machine.watchesUnsized Session.impl).terminal s).rowCount)
                      ev &&
                  (((Session.Machine.watchesUnsized Session.impl).terminal
                          ((Session.Machine.watchesUnsized Session.impl).step s
                              (.bytes id chunk)).1).colCount,
                      ((Session.Machine.watchesUnsized Session.impl).terminal
                          ((Session.Machine.watchesUnsized Session.impl).step s
                              (.bytes id chunk)).1).rowCount) ==
                    Size.after Session.wire.feed
                      ((Session.Machine.watchesUnsized Session.impl).client? s)
                      ((Session.Machine.watchesUnsized Session.impl).roster s)
                      (((Session.Machine.watchesUnsized Session.impl).terminal s).colCount,
                        ((Session.Machine.watchesUnsized Session.impl).terminal s).rowCount)
                      (.bytes id chunk)) =
            true ∧
          ((Session.Machine.watchesUnsized Session.impl).reach o (pre ++ [.bytes id chunk])).map
              (Session.Machine.watchesUnsized Session.impl).terminal =
            ((Session.Machine.watchesUnsized Session.impl).reach o pre).map
              (fun s =>
                bif
                    Rights.inert ((Session.Machine.watchesUnsized Session.impl).client? s id) ||
                      ((Session.Machine.watchesUnsized Session.impl).client? s id).any
                        (Unknown.only Session.wire.feed · chunk) then
                  (Session.Machine.watchesUnsized Session.impl).terminal s
                else
                  (Session.Machine.watchesUnsized Session.impl).terminal
                    ((Session.Machine.watchesUnsized Session.impl).step s
                        (.bytes id chunk)).1) := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_silent :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8),
        ((Session.Machine.without Effect.refuses Session.impl).reach o pre).all
              (fun s =>
                (!Rights.inert
                        ((Session.Machine.without Effect.refuses Session.impl).client? s id) ||
                    ((Session.Machine.without Effect.refuses Session.impl).step s
                          (.bytes id chunk)).2.all
                      (Effect.only id)) &&
                  ((Session.Machine.without Effect.refuses Session.impl).client? s id).all
                    (fun c =>
                      !Unknown.only Session.wire.feed c chunk ||
                        ((Session.Machine.without Effect.refuses Session.impl).step s
                              (.bytes id chunk)).2 ==
                          Unknown.refusals Session.wire.feed c id chunk) &&
                  ((Session.Machine.without Effect.refuses Session.impl).client?
                          ((Session.Machine.without Effect.refuses Session.impl).step s ev).1
                          id).map
                      Rights.of ==
                    Rights.after Session.wire.feed
                      ((Session.Machine.without Effect.refuses Session.impl).client? s)
                      ((Session.Machine.without Effect.refuses Session.impl).roster s).length ev
                      id &&
                  ((Session.Machine.without Effect.refuses Session.impl).step s ev).2.filterMap
                      Effect.ptySize ==
                    Size.owed Session.wire.feed
                      ((Session.Machine.without Effect.refuses Session.impl).client? s)
                      ((Session.Machine.without Effect.refuses Session.impl).roster s)
                      (((Session.Machine.without Effect.refuses Session.impl).terminal s).colCount,
                        ((Session.Machine.without Effect.refuses Session.impl).terminal s).rowCount)
                      ev &&
                  (((Session.Machine.without Effect.refuses Session.impl).terminal
                          ((Session.Machine.without Effect.refuses Session.impl).step s
                              (.bytes id chunk)).1).colCount,
                      ((Session.Machine.without Effect.refuses Session.impl).terminal
                          ((Session.Machine.without Effect.refuses Session.impl).step s
                              (.bytes id chunk)).1).rowCount) ==
                    Size.after Session.wire.feed
                      ((Session.Machine.without Effect.refuses Session.impl).client? s)
                      ((Session.Machine.without Effect.refuses Session.impl).roster s)
                      (((Session.Machine.without Effect.refuses Session.impl).terminal s).colCount,
                        ((Session.Machine.without Effect.refuses Session.impl).terminal s).rowCount)
                      (.bytes id chunk)) =
            true ∧
          ((Session.Machine.without Effect.refuses Session.impl).reach o
                  (pre ++ [.bytes id chunk])).map
              (Session.Machine.without Effect.refuses Session.impl).terminal =
            ((Session.Machine.without Effect.refuses Session.impl).reach o pre).map
              (fun s =>
                bif
                    Rights.inert
                        ((Session.Machine.without Effect.refuses Session.impl).client? s id) ||
                      ((Session.Machine.without Effect.refuses Session.impl).client? s id).any
                        (Unknown.only Session.wire.feed · chunk) then
                  (Session.Machine.without Effect.refuses Session.impl).terminal s
                else
                  (Session.Machine.without Effect.refuses Session.impl).terminal
                    ((Session.Machine.without Effect.refuses Session.impl).step s
                        (.bytes id chunk)).1) := by
  sorry

theorem input_unrecorded (o : Origin Vt.Vt) (evs evs' : List Event)
    (framed : ∀ ev ∈ evs, Framed Session.wire.encode ev)
    (typed : Typed Session.wire.encode evs evs') :
    Session.impl.reach o evs = Session.impl.reach o evs' ∧
      (Session.impl.start o).map
          (fun s => (Session.trace Session.impl.step s evs).2.map Effect.blind) =
        (Session.impl.start o).map
          (fun s => (Session.trace Session.impl.step s evs').2.map Effect.blind) := by
  sorry

@[kills input_unrecorded]
theorem input_unrecorded_rejects_kept :
    ¬∀ (o : Origin Vt.Vt) (evs evs' : List Event),
        (∀ ev ∈ evs, Framed Session.wire.encode ev) →
          Typed Session.wire.encode evs evs' →
          (Session.Machine.keepsInput Session.impl).reach o evs =
              (Session.Machine.keepsInput Session.impl).reach o evs' ∧
            ((Session.Machine.keepsInput Session.impl).start o).map
                (fun s =>
                  (Session.trace (Session.Machine.keepsInput Session.impl).step s evs).2.map
                    Effect.blind) =
              ((Session.Machine.keepsInput Session.impl).start o).map
                (fun s =>
                  (Session.trace (Session.Machine.keepsInput Session.impl).step s evs').2.map
                    Effect.blind) := by
  sorry

@[witness input_unrecorded]
theorem input_unrecorded_applies :
    ∃ (_ : Session.Origin Vt.Vt) (evs : List Session.Event) (evs' : List Session.Event) (_ :
      ∀ (ev : Session.Event), ev ∈ evs → Session.Framed Session.wire.encode ev),
      Session.Typed Session.wire.encode evs evs' := by
  sorry

theorem listing_exact :
    App.ListingExact Display.listing Display.status Terminal.Render.textChar Terminal.Vt.charWidth
      App.Serve.json ExactJSON.encodeLines Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_reply :
    ¬App.ListingExact (Display.Listings.asReplied Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_every_field :
    ¬App.ListingExact (Display.Listings.everyField Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_described :
    ¬App.ListingExact (Display.Listings.described Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_overflow :
    ¬App.ListingExact
        (Display.Listings.overflowing Display.status Terminal.Render.textChar Display.listing)
        Display.status Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json
        ExactJSON.encodeLines Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_join :
    ¬App.ListingExact (Display.Listings.joined Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_all :
    ¬App.ListingExact (Display.Listings.oneCell Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_tsv :
    ¬App.ListingExact (Display.Listings.tsv Display.listing) Display.status Terminal.Render.textChar
        Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines Selector.impl Target.impl
        Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_own :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar Terminal.Vt.charWidth
        App.Serve.json ExactJSON.encodeLines (Selector.Machine.ownList Selector.impl) Target.impl
        Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_memory :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar Terminal.Vt.charWidth
        App.Serve.json ExactJSON.encodeLines Selector.impl Target.impl
        (Import.Importer.recordsNothing Import.impl) := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_single :
    ¬App.ListingExact Display.listing (Display.Statuses.single Display.status)
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

theorem chooser_explicit : Selector.Picker.Explicit Selector.impl Display.listing := by sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_fixed :
    ¬Selector.Picker.Explicit (Selector.Machine.fixed Selector.impl) Display.listing := by sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_empty :
    ¬Selector.Picker.Explicit (Selector.Machine.createsEmpty Selector.impl) Display.listing := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_any :
    ¬Selector.Picker.Explicit (Selector.Machine.createsAny Selector.impl) Display.listing := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_eof :
    ¬Selector.Picker.Explicit (Selector.Machine.eofCancels Selector.impl) Display.listing := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_cancel :
    ¬Selector.Picker.Explicit (Selector.Machine.cancelling Selector.impl) Display.listing := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_clamped :
    ¬Selector.Picker.Explicit (Selector.Machine.clamped Selector.impl) Display.listing := by sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_length :
    ¬Selector.Picker.Explicit (Selector.Machine.queryLength Selector.impl) Display.listing := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_short :
    ¬Selector.Picker.Explicit Selector.impl (Display.Listings.shortHidden Display.listing) := by
  sorry

theorem user_alone :
    Os.env.dirMode = 0o700 ∧
      Os.env.fileMode = 0o600 ∧
      ∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true := by
  sorry

@[kills user_alone]
theorem user_alone_rejects_shared_dirs :
    ¬((Os.Env.sharedDirs Os.env).dirMode = 0o700 ∧
        (Os.Env.sharedDirs Os.env).fileMode = 0o600 ∧
        ∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true) := by
  sorry

@[kills user_alone]
theorem user_alone_rejects_shared_files :
    ¬((Os.Env.sharedFiles Os.env).dirMode = 0o700 ∧
        (Os.Env.sharedFiles Os.env).fileMode = 0o600 ∧
        ∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true) := by
  sorry

@[kills user_alone]
theorem user_alone_rejects_tcp :
    ¬(Os.env.dirMode = 0o700 ∧
        Os.env.fileMode = 0o600 ∧
        ∀ (dir id : String),
          ((Process.listensTcp Session.process).listens dir id).all (·.port.isNone) = true) := by
  sorry

theorem cli_one_meaning : App.CliOneMeaning App.cli Terminal.Mediation.versionNumber := by sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_selector :
    ¬App.CliOneMeaning (App.Cli.noSelector App.cli) Terminal.Mediation.versionNumber := by sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_crossed :
    ¬App.CliOneMeaning (App.Cli.crossed App.cli) Terminal.Mediation.versionNumber := by sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_outside :
    ¬App.CliOneMeaning (App.Cli.timesOut App.cli) Terminal.Mediation.versionNumber := by sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_bare :
    ¬App.CliOneMeaning (App.Cli.bare App.cli) Terminal.Mediation.versionNumber := by sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_aliased :
    ¬App.CliOneMeaning (App.Cli.aliased App.cli) Terminal.Mediation.versionNumber := by sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_hardcoded :
    ¬App.CliOneMeaning (App.Cli.hardcoded App.cli Terminal.Mediation.versionNumber)
        Terminal.Mediation.versionNumber := by
  sorry

theorem one_request :
    App.Serve.OneRequest App.Serve.json App.cli App.Serve.State.init App.Serve.State.phase
      App.Serve.State.client App.Serve.step App.Serve.remote Target.impl := by
  sorry

@[kills one_request]
theorem one_request_rejects_crossed :
    ¬App.Serve.OneRequest (App.Serve.Json.crossedCalls App.Serve.json) App.cli App.Serve.State.init
        App.Serve.State.phase App.Serve.State.client App.Serve.step App.Serve.remote
        Target.impl := by
  sorry

@[kills one_request]
theorem one_request_rejects_outside :
    ¬App.Serve.OneRequest (App.Serve.Json.outside App.Serve.json) App.cli App.Serve.State.init
        App.Serve.State.phase App.Serve.State.client App.Serve.step App.Serve.remote
        Target.impl := by
  sorry

@[kills one_request]
theorem one_request_rejects_cli :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.State.init App.Serve.State.phase
        App.Serve.State.client (Serve.asCli App.Serve.step) App.Serve.remote Target.impl := by
  sorry

@[kills one_request]
theorem one_request_rejects_unshaken :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.State.init App.Serve.State.phase
        App.Serve.State.client App.Serve.step (App.Serve.RemoteClient.unshaken App.Serve.remote)
        Target.impl := by
  sorry

@[kills one_request]
theorem one_request_rejects_remote_crossed :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.State.init App.Serve.State.phase
        App.Serve.State.client App.Serve.step (App.Serve.RemoteClient.crossed App.Serve.remote)
        Target.impl := by
  sorry

theorem serve_is_jsonrpc :
    App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read App.Serve.State.init
      App.Serve.State.phase App.Serve.State.subscription App.Serve.State.watching App.Serve.step
      Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_crossed :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.crossedMethods App.Serve.json) ExactJSON.Value.read
        App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription
        App.Serve.State.watching App.Serve.step Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_strict :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.strict App.Serve.json) ExactJSON.Value.read
        App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription
        App.Serve.State.watching App.Serve.step Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_dataless :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read App.Serve.State.init
        App.Serve.State.phase App.Serve.State.subscription App.Serve.State.watching
        (App.Serve.dataless App.Serve.step) Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_one_by_one :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read App.Serve.State.init
        App.Serve.State.phase App.Serve.State.subscription App.Serve.State.watching
        (App.Serve.oneByOne App.Serve.step) Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_eager :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read App.Serve.State.init
        App.Serve.State.phase App.Serve.State.subscription App.Serve.State.watching
        (App.Serve.eager App.Serve.step) Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_chatty :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read App.Serve.State.init
        App.Serve.State.phase App.Serve.State.subscription App.Serve.State.watching
        (App.Serve.chatty App.Serve.step) Terminal.Mediation.versionNumber App.cli := by
  sorry

theorem subscriptions_exact :
    App.Serve.SubscriptionsExact
      (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
      Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
      Render.rowText App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription
      App.Serve.State.told App.Serve.State.latest App.Serve.State.watching App.Serve.step
      App.Serve.json App.cli App.Serve.screen Session.wire.feed App.Serve.remote Vt.Vt.colCount
      Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_untrimmed :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription
        App.Serve.State.told App.Serve.State.latest App.Serve.State.watching App.Serve.step
        App.Serve.json App.cli
        (App.Serve.Screener.untrimmed App.Serve.screen
          (fun (v : Vt.Vt) => (List.range v.rowCount).map v.getRow))
        Session.wire.feed App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_uncounted :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription
        App.Serve.State.told App.Serve.State.latest App.Serve.State.watching
        (Serve.uncounted App.Serve.step) App.Serve.json App.cli App.Serve.screen Session.wire.feed
        App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unpainted :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription
        App.Serve.State.told App.Serve.State.latest App.Serve.State.watching
        (Serve.unpainted App.Serve.State.watching App.Serve.step) App.Serve.json App.cli
        App.Serve.screen Session.wire.feed App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unframed :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription
        App.Serve.State.told App.Serve.State.latest App.Serve.State.watching App.Serve.step
        App.Serve.json App.cli (App.Serve.Screener.unframed App.Serve.screen) Session.wire.feed
        App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_done_anyway :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription
        App.Serve.State.told App.Serve.State.latest App.Serve.State.watching App.Serve.step
        App.Serve.json (App.Cli.doneAnyway App.cli) App.Serve.screen Session.wire.feed
        App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_every_line :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription
        App.Serve.State.told App.Serve.State.latest App.Serve.State.watching App.Serve.step
        App.Serve.json App.cli (App.Serve.Screener.everyLine App.Serve.screen) Session.wire.feed
        App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_first_change :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription
        App.Serve.State.told App.Serve.State.latest App.Serve.State.watching App.Serve.step
        App.Serve.json App.cli (App.Serve.Screener.firstChange App.Serve.screen) Session.wire.feed
        App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_chatty :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription
        App.Serve.State.told App.Serve.State.latest App.Serve.State.watching
        (Serve.chatty App.Serve.step) App.Serve.json App.cli App.Serve.screen Session.wire.feed
        App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_queued :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription
        App.Serve.State.told App.Serve.State.latest App.Serve.State.watching
        (Serve.queued App.Serve.step) App.Serve.json App.cli App.Serve.screen Session.wire.feed
        App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_keep_all :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription
        App.Serve.State.told App.Serve.State.latest App.Serve.State.watching App.Serve.step
        App.Serve.json App.cli (App.Serve.Screener.keepAll App.Serve.screen) Session.wire.feed
        App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_undecoded :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription
        App.Serve.State.told App.Serve.State.latest App.Serve.State.watching App.Serve.step
        App.Serve.json App.cli App.Serve.screen Session.wire.feed
        (App.Serve.RemoteClient.undecoded App.Serve.remote) Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unmarked :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription
        App.Serve.State.told App.Serve.State.latest App.Serve.State.watching App.Serve.step
        App.Serve.json App.cli (App.Serve.Screener.unmarked App.Serve.screen) Session.wire.feed
        App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_spelled_shadow :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription
        App.Serve.State.told App.Serve.State.latest App.Serve.State.watching App.Serve.step
        App.Serve.json App.cli (App.Serve.Screener.spelledShadow App.Serve.screen) Session.wire.feed
        App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_every_row :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription
        App.Serve.State.told App.Serve.State.latest App.Serve.State.watching App.Serve.step
        App.Serve.json App.cli (App.Serve.Screener.everyRow App.Serve.screen) Session.wire.feed
        App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_first_row :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription
        App.Serve.State.told App.Serve.State.latest App.Serve.State.watching App.Serve.step
        App.Serve.json App.cli (App.Serve.Screener.firstRow App.Serve.screen) Session.wire.feed
        App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_rows :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription
        App.Serve.State.told App.Serve.State.latest App.Serve.State.watching App.Serve.step
        App.Serve.json App.cli (App.Serve.Screener.keepsRows App.Serve.screen) Session.wire.feed
        App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_gridless :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription
        App.Serve.State.told App.Serve.State.latest App.Serve.State.watching
        (Serve.Table.gridless App.Serve.step) App.Serve.json App.cli App.Serve.screen
        Session.wire.feed App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unrelayed :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription
        App.Serve.State.told App.Serve.State.latest App.Serve.State.watching
        (Serve.unrelayed App.Serve.step) App.Serve.json App.cli App.Serve.screen Session.wire.feed
        App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_types_always :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription
        App.Serve.State.told App.Serve.State.latest App.Serve.State.watching
        (Serve.typesAlways App.Serve.step) App.Serve.json App.cli App.Serve.screen Session.wire.feed
        App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_frames_first :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription
        App.Serve.State.told App.Serve.State.latest App.Serve.State.watching App.Serve.step
        App.Serve.json App.cli App.Serve.screen Session.wire.feed App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.framesFirst App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_typist :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription
        App.Serve.State.told App.Serve.State.latest App.Serve.State.watching App.Serve.step
        App.Serve.json App.cli App.Serve.screen Session.wire.feed App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.typist App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_eager :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription
        App.Serve.State.told App.Serve.State.latest App.Serve.State.watching App.Serve.step
        App.Serve.json App.cli App.Serve.screen Session.wire.feed App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks (Serve.Table.Peer.Machine.eager App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_late_parser :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription
        App.Serve.State.told App.Serve.State.latest App.Serve.State.watching App.Serve.step
        App.Serve.json App.cli App.Serve.screen Session.wire.feed App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.lateParser App.Serve.peer) := by
  sorry

theorem names_one_to_one
    (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat))
    (noReplace : Os.Place.NoReplace placed) :
    App.NamesOneToOne placed Session.names Target.impl := by sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_stale :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.stale Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_reid :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.reid Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_self :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.selfClaimed Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_bare :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.bare Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_move :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.alwaysMoves Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_replace :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.replacing Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_keyed :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Session.names (Target.keysOnly Target.impl) := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_any_name :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Session.names (Target.anyKey Target.impl) := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_any_target :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Session.names (Target.anyTarget Target.impl) := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_any_hosts :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Session.names (Target.anyHosts Target.impl) := by
  sorry

theorem one_owner (grant : Claim.State → Nat → Nat → Bool) (exclusive : Claim.Exclusive grant) :
    App.OneOwner grant Session.names Session.process Import.impl := by sorry

@[kills one_owner]
theorem one_owner_rejects_socket :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant (Names.Directory.socketOnly Session.names) Session.process
            Import.impl := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_take :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.takesHeld Session.process) Import.impl := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_saved :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.ignoresSaved Session.process) Import.impl := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_proceed :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.alwaysRuns Session.process) Import.impl := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_started :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.claimsStarted Session.process) Import.impl := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_never :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names Session.process
            (Import.Importer.listsNothing Import.impl) := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_overwrite :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names Session.process
            (Import.Importer.overwrites Import.impl) := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_kept :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant (Names.Directory.keepsLocks Session.names) Session.process
            Import.impl := by
  sorry

theorem runs_what_was_asked : Start.RunsWhatWasAsked Mediation.versionNumber Session.process := by
  sorry

@[kills runs_what_was_asked]
theorem runs_what_was_asked_rejects_passing :
    ¬Start.RunsWhatWasAsked Mediation.versionNumber (Process.unsetsNone Session.process) := by sorry

@[kills runs_what_was_asked]
theorem runs_what_was_asked_rejects_inherited :
    ¬Start.RunsWhatWasAsked Mediation.versionNumber (Process.inheritsIgnored Session.process) := by
  sorry

@[kills runs_what_was_asked]
theorem runs_what_was_asked_rejects_silent :
    ¬Start.RunsWhatWasAsked Mediation.versionNumber (Process.dirOnly Session.process) := by sorry

theorem ending_protocol (o : Origin Vt.Vt) (pre : List Event) (ev : Event) :
    ((ev.ends true).isSome = true →
        (Session.impl.reach o pre).map (fun s => (Session.impl.step s ev).2) =
            (Session.impl.reach o pre).map
              (fun s =>
                Ending.effects ev (Session.impl.roster s)
                  ((Session.impl.step s ev).2.filter Effect.isOutput)) ∧
          (Session.impl.reach o (pre ++ [ev])).map Session.impl.terminal =
            (Session.impl.reach o pre).map Session.impl.terminal) ∧
      ((ev.ends true).isNone = true →
        (Session.impl.reach o pre).all (fun s => (Session.impl.step s ev).2.all (!·.final)) = true ∧
          ((∀ e ∈ pre, (e.ends true).isNone) →
            (Session.impl.reach o pre).all (fun s => (Session.impl.step s ev).2.all (!·.tells)) =
              true)) := by
  sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_recorded :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            ((Session.Machine.recordsAlways Session.impl).reach o pre).map
                  (fun s => ((Session.Machine.recordsAlways Session.impl).step s ev).2) =
                ((Session.Machine.recordsAlways Session.impl).reach o pre).map
                  (fun s =>
                    Ending.effects ev ((Session.Machine.recordsAlways Session.impl).roster s)
                      (((Session.Machine.recordsAlways Session.impl).step s ev).2.filter
                        Effect.isOutput)) ∧
              ((Session.Machine.recordsAlways Session.impl).reach o (pre ++ [ev])).map
                  (Session.Machine.recordsAlways Session.impl).terminal =
                ((Session.Machine.recordsAlways Session.impl).reach o pre).map
                  (Session.Machine.recordsAlways Session.impl).terminal) ∧
          ((ev.ends true).isNone = true →
            ((Session.Machine.recordsAlways Session.impl).reach o pre).all
                  (fun s =>
                    ((Session.Machine.recordsAlways Session.impl).step s ev).2.all (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                ((Session.Machine.recordsAlways Session.impl).reach o pre).all
                    (fun s =>
                      ((Session.Machine.recordsAlways Session.impl).step s ev).2.all (!·.tells)) =
                  true)) := by
  sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_told :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            ((Session.Machine.tellsAlways Session.impl).reach o pre).map
                  (fun s => ((Session.Machine.tellsAlways Session.impl).step s ev).2) =
                ((Session.Machine.tellsAlways Session.impl).reach o pre).map
                  (fun s =>
                    Ending.effects ev ((Session.Machine.tellsAlways Session.impl).roster s)
                      (((Session.Machine.tellsAlways Session.impl).step s ev).2.filter
                        Effect.isOutput)) ∧
              ((Session.Machine.tellsAlways Session.impl).reach o (pre ++ [ev])).map
                  (Session.Machine.tellsAlways Session.impl).terminal =
                ((Session.Machine.tellsAlways Session.impl).reach o pre).map
                  (Session.Machine.tellsAlways Session.impl).terminal) ∧
          ((ev.ends true).isNone = true →
            ((Session.Machine.tellsAlways Session.impl).reach o pre).all
                  (fun s =>
                    ((Session.Machine.tellsAlways Session.impl).step s ev).2.all (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                ((Session.Machine.tellsAlways Session.impl).reach o pre).all
                    (fun s =>
                      ((Session.Machine.tellsAlways Session.impl).step s ev).2.all (!·.tells)) =
                  true)) := by
  sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_dropped :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            ((Session.Machine.without Effect.isFinalScreen Session.impl).reach o pre).map
                  (fun s =>
                    ((Session.Machine.without Effect.isFinalScreen Session.impl).step s ev).2) =
                ((Session.Machine.without Effect.isFinalScreen Session.impl).reach o pre).map
                  (fun s =>
                    Ending.effects ev
                      ((Session.Machine.without Effect.isFinalScreen Session.impl).roster s)
                      (((Session.Machine.without Effect.isFinalScreen Session.impl).step s
                            ev).2.filter
                        Effect.isOutput)) ∧
              ((Session.Machine.without Effect.isFinalScreen Session.impl).reach o
                      (pre ++ [ev])).map
                  (Session.Machine.without Effect.isFinalScreen Session.impl).terminal =
                ((Session.Machine.without Effect.isFinalScreen Session.impl).reach o pre).map
                  (Session.Machine.without Effect.isFinalScreen Session.impl).terminal) ∧
          ((ev.ends true).isNone = true →
            ((Session.Machine.without Effect.isFinalScreen Session.impl).reach o pre).all
                  (fun s =>
                    ((Session.Machine.without Effect.isFinalScreen Session.impl).step s ev).2.all
                      (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                ((Session.Machine.without Effect.isFinalScreen Session.impl).reach o pre).all
                    (fun s =>
                      ((Session.Machine.without Effect.isFinalScreen Session.impl).step s ev).2.all
                        (!·.tells)) =
                  true)) := by
  sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_unstopped :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            ((Session.Machine.without Effect.stops Session.impl).reach o pre).map
                  (fun s => ((Session.Machine.without Effect.stops Session.impl).step s ev).2) =
                ((Session.Machine.without Effect.stops Session.impl).reach o pre).map
                  (fun s =>
                    Ending.effects ev ((Session.Machine.without Effect.stops Session.impl).roster s)
                      (((Session.Machine.without Effect.stops Session.impl).step s ev).2.filter
                        Effect.isOutput)) ∧
              ((Session.Machine.without Effect.stops Session.impl).reach o (pre ++ [ev])).map
                  (Session.Machine.without Effect.stops Session.impl).terminal =
                ((Session.Machine.without Effect.stops Session.impl).reach o pre).map
                  (Session.Machine.without Effect.stops Session.impl).terminal) ∧
          ((ev.ends true).isNone = true →
            ((Session.Machine.without Effect.stops Session.impl).reach o pre).all
                  (fun s =>
                    ((Session.Machine.without Effect.stops Session.impl).step s ev).2.all
                      (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                ((Session.Machine.without Effect.stops Session.impl).reach o pre).all
                    (fun s =>
                      ((Session.Machine.without Effect.stops Session.impl).step s ev).2.all
                        (!·.tells)) =
                  true)) := by
  sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_unsaved :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            ((Session.Machine.without Effect.saves Session.impl).reach o pre).map
                  (fun s => ((Session.Machine.without Effect.saves Session.impl).step s ev).2) =
                ((Session.Machine.without Effect.saves Session.impl).reach o pre).map
                  (fun s =>
                    Ending.effects ev ((Session.Machine.without Effect.saves Session.impl).roster s)
                      (((Session.Machine.without Effect.saves Session.impl).step s ev).2.filter
                        Effect.isOutput)) ∧
              ((Session.Machine.without Effect.saves Session.impl).reach o (pre ++ [ev])).map
                  (Session.Machine.without Effect.saves Session.impl).terminal =
                ((Session.Machine.without Effect.saves Session.impl).reach o pre).map
                  (Session.Machine.without Effect.saves Session.impl).terminal) ∧
          ((ev.ends true).isNone = true →
            ((Session.Machine.without Effect.saves Session.impl).reach o pre).all
                  (fun s =>
                    ((Session.Machine.without Effect.saves Session.impl).step s ev).2.all
                      (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                ((Session.Machine.without Effect.saves Session.impl).reach o pre).all
                    (fun s =>
                      ((Session.Machine.without Effect.saves Session.impl).step s ev).2.all
                        (!·.tells)) =
                  true)) := by
  sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_silent :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            ((Session.Machine.without Effect.tells Session.impl).reach o pre).map
                  (fun s => ((Session.Machine.without Effect.tells Session.impl).step s ev).2) =
                ((Session.Machine.without Effect.tells Session.impl).reach o pre).map
                  (fun s =>
                    Ending.effects ev ((Session.Machine.without Effect.tells Session.impl).roster s)
                      (((Session.Machine.without Effect.tells Session.impl).step s ev).2.filter
                        Effect.isOutput)) ∧
              ((Session.Machine.without Effect.tells Session.impl).reach o (pre ++ [ev])).map
                  (Session.Machine.without Effect.tells Session.impl).terminal =
                ((Session.Machine.without Effect.tells Session.impl).reach o pre).map
                  (Session.Machine.without Effect.tells Session.impl).terminal) ∧
          ((ev.ends true).isNone = true →
            ((Session.Machine.without Effect.tells Session.impl).reach o pre).all
                  (fun s =>
                    ((Session.Machine.without Effect.tells Session.impl).step s ev).2.all
                      (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                ((Session.Machine.without Effect.tells Session.impl).reach o pre).all
                    (fun s =>
                      ((Session.Machine.without Effect.tells Session.impl).step s ev).2.all
                        (!·.tells)) =
                  true)) := by
  sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_hung_up :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            ((Session.Machine.closesFirst Session.impl).reach o pre).map
                  (fun s => ((Session.Machine.closesFirst Session.impl).step s ev).2) =
                ((Session.Machine.closesFirst Session.impl).reach o pre).map
                  (fun s =>
                    Ending.effects ev ((Session.Machine.closesFirst Session.impl).roster s)
                      (((Session.Machine.closesFirst Session.impl).step s ev).2.filter
                        Effect.isOutput)) ∧
              ((Session.Machine.closesFirst Session.impl).reach o (pre ++ [ev])).map
                  (Session.Machine.closesFirst Session.impl).terminal =
                ((Session.Machine.closesFirst Session.impl).reach o pre).map
                  (Session.Machine.closesFirst Session.impl).terminal) ∧
          ((ev.ends true).isNone = true →
            ((Session.Machine.closesFirst Session.impl).reach o pre).all
                  (fun s =>
                    ((Session.Machine.closesFirst Session.impl).step s ev).2.all (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                ((Session.Machine.closesFirst Session.impl).reach o pre).all
                    (fun s =>
                      ((Session.Machine.closesFirst Session.impl).step s ev).2.all (!·.tells)) =
                  true)) := by
  sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_unvalidated :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            ((Session.Machine.unvalidated Session.impl).reach o pre).map
                  (fun s => ((Session.Machine.unvalidated Session.impl).step s ev).2) =
                ((Session.Machine.unvalidated Session.impl).reach o pre).map
                  (fun s =>
                    Ending.effects ev ((Session.Machine.unvalidated Session.impl).roster s)
                      (((Session.Machine.unvalidated Session.impl).step s ev).2.filter
                        Effect.isOutput)) ∧
              ((Session.Machine.unvalidated Session.impl).reach o (pre ++ [ev])).map
                  (Session.Machine.unvalidated Session.impl).terminal =
                ((Session.Machine.unvalidated Session.impl).reach o pre).map
                  (Session.Machine.unvalidated Session.impl).terminal) ∧
          ((ev.ends true).isNone = true →
            ((Session.Machine.unvalidated Session.impl).reach o pre).all
                  (fun s =>
                    ((Session.Machine.unvalidated Session.impl).step s ev).2.all (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                ((Session.Machine.unvalidated Session.impl).reach o pre).all
                    (fun s =>
                      ((Session.Machine.unvalidated Session.impl).step s ev).2.all (!·.tells)) =
                  true)) := by
  sorry

theorem stops_exactly (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat)
    (chunk : List UInt8) (gone : UInt32 → Nat → Nat → Bool) (ends : Signal.Ends gone)
    (member reaches : Nat → Nat → Bool) (group : Os.Signal.Group member reaches) (program : Nat)
    (alive : List Nat) (members : alive.all (member program) = true) :
    (Session.impl.reach o pre).all
          (fun s =>
            !((Session.impl.step s ev).2.any Effect.stops) ||
              ((ev.ends true).isSome || ev.kills Session.wire.feed (Session.impl.client? s))) =
        true ∧
      (Session.impl.reach o pre).all
          (fun s =>
            (!((Session.impl.step s ev).2.any Effect.saves) ||
                (ev.isTick || ev.leaves Session.wire.feed (Session.impl.client? s) ||
                  (ev.ends true).isSome)) &&
              (!((Session.impl.step s ev).2.any Effect.drops) || (ev.ends true).isSome)) =
        true ∧
      (Session.impl.reach o pre).all
          (fun s =>
            Kill.heeded Session.wire.feed (Session.impl.client? s id) id chunk
              (Session.impl.step s (.bytes id chunk)).2) =
        true ∧
      (Session.impl.reach o (pre ++ [.bytes id chunk])).map Session.impl.terminal =
        (Session.impl.reach o pre).map
          (fun s =>
            bif (Session.impl.client? s id).any (Kill.first Session.wire.feed · chunk) then
              Session.impl.terminal s
            else Session.impl.terminal (Session.impl.step s (.bytes id chunk)).1) ∧
      (Session.impl.reach o pre).all
          (fun s => (Session.impl.step s (.closed id)).2.all Effect.closeOnly) =
        true ∧
      (Session.impl.reach o (pre ++ [.closed id])).map Session.impl.terminal =
        (Session.impl.reach o pre).map Session.impl.terminal ∧
      (Session.process.ending.head?.map (·.signal)) = some 1 ∧
      Session.process.ending.foldl (Stop.survivors (Stop.reach program reaches) gone) alive =
        [] := by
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
                  ((Session.Machine.killExits Session.impl).reach o pre).all
                        (fun s =>
                          !(((Session.Machine.killExits Session.impl).step s ev).2.any
                                Effect.stops) ||
                            ((ev.ends true).isSome ||
                              ev.kills Session.wire.feed
                                ((Session.Machine.killExits Session.impl).client? s))) =
                      true ∧
                    ((Session.Machine.killExits Session.impl).reach o pre).all
                        (fun s =>
                          (!(((Session.Machine.killExits Session.impl).step s ev).2.any
                                  Effect.saves) ||
                              (ev.isTick ||
                                ev.leaves Session.wire.feed
                                  ((Session.Machine.killExits Session.impl).client? s) ||
                                (ev.ends true).isSome)) &&
                            (!(((Session.Machine.killExits Session.impl).step s ev).2.any
                                  Effect.drops) ||
                              (ev.ends true).isSome)) =
                      true ∧
                    ((Session.Machine.killExits Session.impl).reach o pre).all
                        (fun s =>
                          Kill.heeded Session.wire.feed
                            ((Session.Machine.killExits Session.impl).client? s id) id chunk
                            ((Session.Machine.killExits Session.impl).step s (.bytes id chunk)).2) =
                      true ∧
                    ((Session.Machine.killExits Session.impl).reach o
                            (pre ++ [.bytes id chunk])).map
                        (Session.Machine.killExits Session.impl).terminal =
                      ((Session.Machine.killExits Session.impl).reach o pre).map
                        (fun s =>
                          bif
                              ((Session.Machine.killExits Session.impl).client? s id).any
                                (Kill.first Session.wire.feed · chunk) then
                            (Session.Machine.killExits Session.impl).terminal s
                          else
                            (Session.Machine.killExits Session.impl).terminal
                              ((Session.Machine.killExits Session.impl).step s
                                  (.bytes id chunk)).1) ∧
                    ((Session.Machine.killExits Session.impl).reach o pre).all
                        (fun s =>
                          ((Session.Machine.killExits Session.impl).step s (.closed id)).2.all
                            Effect.closeOnly) =
                      true ∧
                    ((Session.Machine.killExits Session.impl).reach o (pre ++ [.closed id])).map
                        (Session.Machine.killExits Session.impl).terminal =
                      ((Session.Machine.killExits Session.impl).reach o pre).map
                        (Session.Machine.killExits Session.impl).terminal ∧
                    (Session.process.ending.head?.map (·.signal)) = some 1 ∧
                    Session.process.ending.foldl (Stop.survivors (Stop.reach program reaches) gone)
                        alive =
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
                  ((Session.Machine.stopsOnClose Session.impl).reach o pre).all
                        (fun s =>
                          !(((Session.Machine.stopsOnClose Session.impl).step s ev).2.any
                                Effect.stops) ||
                            ((ev.ends true).isSome ||
                              ev.kills Session.wire.feed
                                ((Session.Machine.stopsOnClose Session.impl).client? s))) =
                      true ∧
                    ((Session.Machine.stopsOnClose Session.impl).reach o pre).all
                        (fun s =>
                          (!(((Session.Machine.stopsOnClose Session.impl).step s ev).2.any
                                  Effect.saves) ||
                              (ev.isTick ||
                                ev.leaves Session.wire.feed
                                  ((Session.Machine.stopsOnClose Session.impl).client? s) ||
                                (ev.ends true).isSome)) &&
                            (!(((Session.Machine.stopsOnClose Session.impl).step s ev).2.any
                                  Effect.drops) ||
                              (ev.ends true).isSome)) =
                      true ∧
                    ((Session.Machine.stopsOnClose Session.impl).reach o pre).all
                        (fun s =>
                          Kill.heeded Session.wire.feed
                            ((Session.Machine.stopsOnClose Session.impl).client? s id) id chunk
                            ((Session.Machine.stopsOnClose Session.impl).step s
                                (.bytes id chunk)).2) =
                      true ∧
                    ((Session.Machine.stopsOnClose Session.impl).reach o
                            (pre ++ [.bytes id chunk])).map
                        (Session.Machine.stopsOnClose Session.impl).terminal =
                      ((Session.Machine.stopsOnClose Session.impl).reach o pre).map
                        (fun s =>
                          bif
                              ((Session.Machine.stopsOnClose Session.impl).client? s id).any
                                (Kill.first Session.wire.feed · chunk) then
                            (Session.Machine.stopsOnClose Session.impl).terminal s
                          else
                            (Session.Machine.stopsOnClose Session.impl).terminal
                              ((Session.Machine.stopsOnClose Session.impl).step s
                                  (.bytes id chunk)).1) ∧
                    ((Session.Machine.stopsOnClose Session.impl).reach o pre).all
                        (fun s =>
                          ((Session.Machine.stopsOnClose Session.impl).step s (.closed id)).2.all
                            Effect.closeOnly) =
                      true ∧
                    ((Session.Machine.stopsOnClose Session.impl).reach o (pre ++ [.closed id])).map
                        (Session.Machine.stopsOnClose Session.impl).terminal =
                      ((Session.Machine.stopsOnClose Session.impl).reach o pre).map
                        (Session.Machine.stopsOnClose Session.impl).terminal ∧
                    (Session.process.ending.head?.map (·.signal)) = some 1 ∧
                    Session.process.ending.foldl (Stop.survivors (Stop.reach program reaches) gone)
                        alive =
                      [] := by
  sorry

@[kills stops_exactly]
theorem stops_exactly_rejects_exits_on_close :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              ∀ (program : Nat) (alive : List Nat),
                alive.all (member program) = true →
                  ((Session.Machine.exitsOnClose Session.impl).reach o pre).all
                        (fun s =>
                          !(((Session.Machine.exitsOnClose Session.impl).step s ev).2.any
                                Effect.stops) ||
                            ((ev.ends true).isSome ||
                              ev.kills Session.wire.feed
                                ((Session.Machine.exitsOnClose Session.impl).client? s))) =
                      true ∧
                    ((Session.Machine.exitsOnClose Session.impl).reach o pre).all
                        (fun s =>
                          (!(((Session.Machine.exitsOnClose Session.impl).step s ev).2.any
                                  Effect.saves) ||
                              (ev.isTick ||
                                ev.leaves Session.wire.feed
                                  ((Session.Machine.exitsOnClose Session.impl).client? s) ||
                                (ev.ends true).isSome)) &&
                            (!(((Session.Machine.exitsOnClose Session.impl).step s ev).2.any
                                  Effect.drops) ||
                              (ev.ends true).isSome)) =
                      true ∧
                    ((Session.Machine.exitsOnClose Session.impl).reach o pre).all
                        (fun s =>
                          Kill.heeded Session.wire.feed
                            ((Session.Machine.exitsOnClose Session.impl).client? s id) id chunk
                            ((Session.Machine.exitsOnClose Session.impl).step s
                                (.bytes id chunk)).2) =
                      true ∧
                    ((Session.Machine.exitsOnClose Session.impl).reach o
                            (pre ++ [.bytes id chunk])).map
                        (Session.Machine.exitsOnClose Session.impl).terminal =
                      ((Session.Machine.exitsOnClose Session.impl).reach o pre).map
                        (fun s =>
                          bif
                              ((Session.Machine.exitsOnClose Session.impl).client? s id).any
                                (Kill.first Session.wire.feed · chunk) then
                            (Session.Machine.exitsOnClose Session.impl).terminal s
                          else
                            (Session.Machine.exitsOnClose Session.impl).terminal
                              ((Session.Machine.exitsOnClose Session.impl).step s
                                  (.bytes id chunk)).1) ∧
                    ((Session.Machine.exitsOnClose Session.impl).reach o pre).all
                        (fun s =>
                          ((Session.Machine.exitsOnClose Session.impl).step s (.closed id)).2.all
                            Effect.closeOnly) =
                      true ∧
                    ((Session.Machine.exitsOnClose Session.impl).reach o (pre ++ [.closed id])).map
                        (Session.Machine.exitsOnClose Session.impl).terminal =
                      ((Session.Machine.exitsOnClose Session.impl).reach o pre).map
                        (Session.Machine.exitsOnClose Session.impl).terminal ∧
                    (Session.process.ending.head?.map (·.signal)) = some 1 ∧
                    Session.process.ending.foldl (Stop.survivors (Stop.reach program reaches) gone)
                        alive =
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
                  (Session.impl.reach o pre).all
                        (fun s =>
                          !((Session.impl.step s ev).2.any Effect.stops) ||
                            ((ev.ends true).isSome ||
                              ev.kills Session.wire.feed (Session.impl.client? s))) =
                      true ∧
                    (Session.impl.reach o pre).all
                        (fun s =>
                          (!((Session.impl.step s ev).2.any Effect.saves) ||
                              (ev.isTick || ev.leaves Session.wire.feed (Session.impl.client? s) ||
                                (ev.ends true).isSome)) &&
                            (!((Session.impl.step s ev).2.any Effect.drops) ||
                              (ev.ends true).isSome)) =
                      true ∧
                    (Session.impl.reach o pre).all
                        (fun s =>
                          Kill.heeded Session.wire.feed (Session.impl.client? s id) id chunk
                            (Session.impl.step s (.bytes id chunk)).2) =
                      true ∧
                    (Session.impl.reach o (pre ++ [.bytes id chunk])).map Session.impl.terminal =
                      (Session.impl.reach o pre).map
                        (fun s =>
                          bif
                              (Session.impl.client? s id).any
                                (Kill.first Session.wire.feed · chunk) then
                            Session.impl.terminal s
                          else Session.impl.terminal (Session.impl.step s (.bytes id chunk)).1) ∧
                    (Session.impl.reach o pre).all
                        (fun s => (Session.impl.step s (.closed id)).2.all Effect.closeOnly) =
                      true ∧
                    (Session.impl.reach o (pre ++ [.closed id])).map Session.impl.terminal =
                      (Session.impl.reach o pre).map Session.impl.terminal ∧
                    ((Process.pidOnly Session.process).ending.head?.map (·.signal)) = some 1 ∧
                    (Process.pidOnly Session.process).ending.foldl
                        (Stop.survivors (Stop.reach program reaches) gone) alive =
                      [] := by
  sorry

theorem answers_true (afterSave : List UInt8 → Option (List UInt8)) (kept : Record.Kept afterSave) :
    App.AnswersTrue.of Session.store Import.impl App.client Session.process Session.impl
      afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_hangup :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store (Import.Importer.hangsUp Import.impl) App.client
            Session.process Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_resume :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.alwaysResumes App.client)
            Session.process Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_unknown :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of (Checkpoint.Store.unknowing Session.store) Import.impl App.client
            Session.process Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_running :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of (Checkpoint.Store.alwaysRunning Session.store) Import.impl App.client
            Session.process Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_failed :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.waitFails App.client)
            Session.process Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_drain :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl
            (App.Client.drainOnly App.client Session.process.drainTimeoutMs) Session.process
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_lock :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.byLock App.client)
            Session.process Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_saved_unknown :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl App.client Session.process
            (Session.Machine.savedUnknown Session.impl) afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_silence :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl App.client Session.process
            (Session.Machine.silent Session.impl) afterSave := by
  sorry

theorem daemon_performs_model {S Plan : Type} (step : S → Event → S × List (Effect Plan))
    {m : Type → Type} [Monad m] [LawfulMonad m] {World : Type}
    (execute : S → World → (eff : Effect Plan) → m (World × Driver.Reply eff))
    (r : Driver.Result S World) (events : List Event) :
    Session.drive.run step execute r events = Driver.spec step execute r events := by sorry

@[kills daemon_performs_model]
theorem daemon_performs_model_rejects_deaf :
    ¬∀ {S Plan : Type} (step : S → Event → S × List (Effect Plan)) {m : Type → Type} [Monad m]
        [LawfulMonad m] {World : Type}
        (execute : S → World → (eff : Effect Plan) → m (World × Driver.Reply eff))
        (r : Driver.Result S World) (events : List Event),
        (Driver.deaf Session.drive).run step execute r events =
          Driver.spec step execute r events := by
  sorry

@[kills daemon_performs_model]
theorem daemon_performs_model_rejects_restless :
    ¬∀ {S Plan : Type} (step : S → Event → S × List (Effect Plan)) {m : Type → Type} [Monad m]
        [LawfulMonad m] {World : Type}
        (execute : S → World → (eff : Effect Plan) → m (World × Driver.Reply eff))
        (r : Driver.Result S World) (events : List Event),
        (Driver.restless Session.drive).run step execute r events =
          Driver.spec step execute r events := by
  sorry

theorem bounded : App.Bounded.of Session.impl Session.process App.client Import.impl := by sorry

@[kills bounded]
theorem bounded_rejects_crowded :
    ¬App.Bounded.of (Session.Machine.crowded Session.impl) Session.process App.client
        Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_overfull :
    ¬App.Bounded.of (Session.Machine.overfull Vt.Vt.colCount Session.impl) Session.process
        App.client Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_oversize :
    ¬App.Bounded.of (Session.Machine.oversends Session.impl) Session.process App.client
        Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_twice :
    ¬App.Bounded.of (Session.Machine.resizesTwice Session.impl) Session.process App.client
        Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_poll :
    ¬App.Bounded.of (Session.Machine.polls Session.impl) Session.process App.client
        Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_polling :
    ¬App.Bounded.of Session.impl (Process.polling Session.process) App.client Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_eager :
    ¬App.Bounded.of Session.impl (Process.eager Session.process) App.client Import.impl := by sorry

@[kills bounded]
theorem bounded_rejects_held :
    ¬App.Bounded.of Session.impl Session.process (App.Client.heldThrough App.client)
        Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_inside :
    ¬App.Bounded.of Session.impl Session.process (App.Client.writesInside App.client)
        Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_unbounded :
    ¬App.Bounded.of Session.impl Session.process App.client
        (Import.Importer.uncapped Import.impl) := by
  sorry

theorem upgrade_continues (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat)
    (keeps : Os.Exec.Keeps exec) :
    App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
      Vt.Vt.quiet Session.impl Session.process App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_rebuilt :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet (Session.Machine.rebuilt Session.impl) Session.process App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_unconnected :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet Session.impl (Process.dropsConns Session.process) App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_unprobed :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet Session.impl (Process.unprobed Session.process) App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_unasked :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet Session.impl (Process.skipsTake Session.process) App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_credulous :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet Session.impl (Process.takesAll Session.process) App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_kept :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet Session.impl Session.process (App.Client.keeps App.client) exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_equal :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet Session.impl Session.process (App.Client.anyBuild App.client) exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_watcher :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet Session.impl Session.process (App.Client.anyMode App.client) exec := by
  sorry

theorem formats_round_trip (afterSave : List UInt8 → Option (List UInt8))
    (kept : Record.Kept afterSave) :
    Session.FormatsRoundTrip.of Session.wire Session.impl Session.store Vt.Vt.init Vt.Vt.feed
      Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_silence :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.silent Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_one :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.uncut Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_any :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.anyLevel Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_unread :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.asSent Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_dropped :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.dropsProtocol Session.wire) Session.impl
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_empty :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire (Session.Machine.unreported Session.impl)
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_unversioned :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire (Session.Machine.unversioned Session.impl)
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_refusal :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.refusing Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_fixed :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.savesOnly Session.store ⟨Vt.Vt.init 1 1, "x", []⟩) Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_stored :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.forgetsDescription Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_current :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.versionBlind Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  sorry

theorem resume_restores :
    App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
      Vt.Vt.Decodable Session.impl Import.impl := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_fresh :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.Machine.bootsBlank (Vt.Vt.init 1 1) Session.impl) Import.impl := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_missing :
    ¬App.ResumeRestores.of (App.Client.damagedAsMissing App.client Session.store) Session.store
        Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.impl
        Import.impl := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_blank :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable Session.impl (Import.Importer.blank Import.impl (Vt.Vt.init 1 1)) := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_final_first :
    ¬App.ResumeRestores.of (App.Client.finalFirst App.client) Session.store Vt.Vt.init Vt.Vt.feed
        Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.impl Import.impl := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_checkpoint_only :
    ¬App.ResumeRestores.of (App.Client.checkpointOnly App.client) Session.store Vt.Vt.init
        Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.impl Import.impl := by
  sorry

theorem writes_clean :
    App.WritesClean.of Display.listing App.Serve.json Session.impl Selector.impl Terminal.Title.ansi
      Terminal.Title.update Terminal.Render.screenText Terminal.Render.history
      Terminal.Render.leaveAnsi := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_escaped_row :
    ¬App.WritesClean.of (Display.Listings.escapedRow Display.listing) App.Serve.json Session.impl
        Selector.impl Terminal.Title.ansi Terminal.Title.update Terminal.Render.screenText
        Terminal.Render.history Terminal.Render.leaveAnsi := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_reset :
    ¬App.WritesClean.of (Display.Listings.resetting Display.listing) App.Serve.json Session.impl
        Selector.impl Terminal.Title.ansi Terminal.Title.update Terminal.Render.screenText
        Terminal.Render.history Terminal.Render.leaveAnsi := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_raw :
    ¬App.WritesClean.of Display.listing (App.Serve.Json.raw App.Serve.json) Session.impl
        Selector.impl Terminal.Title.ansi Terminal.Title.update Terminal.Render.screenText
        Terminal.Render.history Terminal.Render.leaveAnsi := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_escaped_info :
    ¬App.WritesClean.of Display.listing App.Serve.json (Session.Machine.escapedInfo Session.impl)
        Selector.impl Terminal.Title.ansi Terminal.Title.update Terminal.Render.screenText
        Terminal.Render.history Terminal.Render.leaveAnsi := by
  sorry

theorem signals_standard : App.Signals.Standard App.cli Session.process Os.env := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_zero :
    ¬App.Signals.Standard (App.Cli.zero App.cli) Session.process Os.env := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_lumped :
    ¬App.Signals.Standard (App.Cli.lumped App.cli) Session.process Os.env := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_alike :
    ¬App.Signals.Standard App.cli (Process.alike Session.process) Os.env := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_presence :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.colorByPresence Os.env) := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_fixed :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.fixedShell Os.env) := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_never :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.neverDetaches Os.env) := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_shared :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.sharedRemotes Os.env) := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_gone :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.goneResume Os.env) := by sorry

theorem crash_costs_last_save (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray)
    (durable : Disk.Durable afterCrash) :
    App.CrashCostsLastSave.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
      Vt.Vt.quiesce Vt.Vt.Decodable Session.impl afterCrash := by
  sorry

@[kills crash_costs_last_save]
theorem crash_costs_last_save_rejects_fresh :
    ¬∀ (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray),
        Disk.Durable afterCrash →
          App.CrashCostsLastSave.of (App.Client.alwaysFresh App.client) Session.store Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.impl afterCrash := by
  sorry

@[kills crash_costs_last_save]
theorem crash_costs_last_save_rejects_unsaved :
    ¬∀ (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray),
        Disk.Durable afterCrash →
          App.CrashCostsLastSave.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable (Session.Machine.without Effect.saves Session.impl)
            afterCrash := by
  sorry

@[kills crash_costs_last_save]
theorem crash_costs_last_save_rejects_never :
    ¬∀ (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray),
        Disk.Durable afterCrash →
          App.CrashCostsLastSave.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable (Session.Machine.neverWakes Session.impl) afterCrash := by
  sorry

theorem status_declared : App.StatusDeclared Display.status Display.listing := by sorry

@[kills status_declared]
theorem status_declared_rejects_idle :
    ¬App.StatusDeclared (Display.Statuses.allIdle Display.status) Display.listing := by sorry

@[kills status_declared]
theorem status_declared_rejects_lumped :
    ¬App.StatusDeclared (Display.Statuses.lumped Display.status) Display.listing := by sorry

@[kills status_declared]
theorem status_declared_rejects_single :
    ¬App.StatusDeclared (Display.Statuses.single Display.status) Display.listing := by sorry

@[kills status_declared]
theorem status_declared_rejects_unknown_icon :
    ¬App.StatusDeclared (Display.Statuses.unknownIcon Display.status) Display.listing := by sorry

@[kills status_declared]
theorem status_declared_rejects_count :
    ¬App.StatusDeclared (Display.Statuses.counting Display.status) Display.listing := by sorry

@[kills status_declared]
theorem status_declared_rejects_unknown_rows :
    ¬App.StatusDeclared Display.status (Display.Listings.unknownRows Display.listing) := by sorry

@[kills status_declared]
theorem status_declared_rejects_idle_rows :
    ¬App.StatusDeclared Display.status (Display.Listings.idleRows Display.listing) := by sorry

theorem views_stable :
    App.ViewsStable.of Selector.impl
      (fun v : Vt.Vt =>
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
          v.atBoundary = true ∧
          v.getModes.insert = false ∧
          v.getModes.wrap = true ∧
          v.getModes.origin = false ∧
          (Vt.stick v).top = 0 ∧
          (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
      Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_resort :
    ¬App.ViewsStable.of (Selector.Machine.resorting Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_top :
    ¬App.ViewsStable.of (Selector.Machine.toTop Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_full :
    ¬App.ViewsStable.of (Selector.Machine.repaintsAll Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_polling :
    ¬App.ViewsStable.of (Selector.Machine.polling Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_window :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount
        (Session.Machine.windowed Session.impl) Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_first :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl
        (Display.Listings.summaryFirst Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_every_sample :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl
        (Display.Listings.everySample Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_self :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl
        (Display.Listings.withSelf Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_arrival :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl
        (Display.Listings.arrival Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_activity :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl
        (Display.Listings.byActivity Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_done_above :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl
        (Display.Listings.doneAboveLive Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_ended_above_saved :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl
        (Display.Listings.endedAboveSaved Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_none :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl
        (Display.Listings.unordered Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_lexicographic :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl
        (Display.Listings.lexicographic Display.listing) := by
  sorry

end Linger
