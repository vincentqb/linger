module

public import Linger.Display.CoreSpec
import Terminal.CoreCode.Title

public section

/-! # Linger.Display.Alert — another session's ask, told to the terminal of a client attached

**An alert says once that a session began to ask.** A client attached to one session samples the
others' attention for its title once a second, and when each one's ask, `⚑`, began, as its daemon
dated it in the name's end record (`startFields`). A sample names exactly the sessions whose ask
began after the client attached and after every ask of theirs it knew of, other than the client's
own, whose bell and notifications already reach its terminal (`announce_changes`): so an ask is
told once, never one that began before the attach, however late its record says it, and a record
that lags shows only an ask known before (`known`). An ask with no start is never told: one that a
daemon older than dated asks publishes, or one that a daemon's image found standing when it began.
Each is told as one OSC 9 desktop notification, the name and the session's notification text, or
`bell`, as clean text (`notification_clean`). A session whose daemon does not answer within a
sample's window counts what it counted before (`held`), so that a late daemon changes no count. -/

namespace Linger.Display.Alert

open Linger.Display.Status (Attention)

/-- The sessions to tell of after a sample, in `current`'s order: of `current`, each session's
name and when its ask began, when it asks and its daemon dated the ask, those other than `own`
whose ask began after `since`, when the client attached, and after every ask of theirs in
`known`. -/
def announce (since : Nat) (known : List (String × Nat)) (current : List (String × Option Nat))
    (own : String) : List String :=
  (current.filter fun row =>
        row.1 != own &&
          row.2.any fun start =>
            since < start && known.all fun k => k.1 != row.1 || k.2 < start).map
    (·.1)

/-- What a client knows of each session's asks after a sample: for each session of `current`, the
latest start of the asks that `before` and `current` show of it, so that an ask a later sample
shows again, or a record that lags shows older than one known, is no news. A session `current`
does not list is let go, so that what a client knows is no longer than a sample
(`known_length`). -/
def known (before : List (String × Nat)) (current : List (String × Option Nat)) :
    List (String × Nat) :=
  current.filterMap fun row => (((before.lookup row.1).toList ++ row.2.toList).max?).map (row.1, ·)

/-- The field of a sample's row that says when the session's ask began, as its end record says,
in milliseconds of the host's monotonic clock: none for no ask, or one with no start. -/
def startFields : Option Nat → List (String × String)
  | some start => [("askedAt", toString start)]
  | none => []

/-- Each of a sample's rows' name and when its ask began, as `startFields` says it. -/
def starts (rows : List (List (String × String))) : List (String × Option Nat) :=
  rows.map fun row => ((row.lookup "name").getD "", (row.lookup "askedAt").bind String.toNat?)

/-- The attention a sample counts of each of `rows`, by its name: what `status` says of it, but
for a live row whose daemon gave no answer within the sample's window, whose status is unknown,
what `previous`, the sample before, counted for its name, when it counted anything. A late daemon
changes no count and is told no second time: what it last answered stands until it answers
again. -/
@[expose]
def held (status : List (String × String) → Linger.Display.Status.Status)
    (previous : Option (List (String × Attention))) (rows : List (List (String × String))) :
    List (String × Attention) :=
  rows.map fun row =>
    ((row.lookup "name").getD "",
      if row.lookup "state" = some "live" ∧ (status row).state = .unknown then
        (previous.bind fun before => before.lookup ((row.lookup "name").getD "")).getD
          (status row).attention
      else (status row).attention)

/-- What a notification of session `name`'s ask says: its name, then its notification's text,
or `bell` when it rang the bell, cleaned as a title is and held to a title's length, each
bidirectional control drawn as U+FFFD (`drawnChar`). -/
def text (name notice : String) : List Char :=
  (Terminal.Title.payload s!"{name}: {if notice.isEmpty then "bell" else notice}").map drawnChar

/-- The desktop notification that tells a terminal session `name` asks: one OSC 9, ended by ST. -/
def notification (name notice : String) : List UInt8 := (Piece.notify (text name notice)).bytes

end Linger.Display.Alert
