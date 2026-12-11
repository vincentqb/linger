module

public import Linger.Selector.CoreSpec

public section

/-! # The selector's wrong parts

The wrong transitions of a chooser visit and the wrong choosers the kills put in place of linger's,
each with what it gets wrong, over `Linger.Selector.CoreSpec`. `Challenge.lean` imports this
module for its kills. Bodies are exposed: each definition here is its own specification. -/

namespace Linger.Selector.Picker

/-- A wrong transition: `step` with its moves clamped, as the chooser's were before they cycled:
up stops at the first row, and down moves only onto a row Enter acts on, so it stops at the last.
The headline that the moves cycle is shown to reject it. -/
@[expose]
def clamped (step : State → Key → Outcome) (s : State) : Key → Outcome
  | .up => .stay { s with cursor := s.cursor - 1 }
  | .down =>
    match step { s with cursor := s.cursor + 1 } .accept with
    | .stay _ => .stay s
    | _ => .stay { s with cursor := s.cursor + 1 }
  | key => step s key

/-- A wrong part: a chooser that reads a list of its own, one session `mine`, whatever the listing
it runs prints. -/
@[expose]
def ownList (_ : String) : Except String Snapshot :=
  .ok { candidates := ["mine"], records := [[("name", "mine")]] }

/-- A wrong transition: `step`, but Ctrl-D ends the visit whatever the query holds. The headline
that Ctrl-D ends a visit only on an empty query is shown to reject it. -/
@[expose]
def eofCancels (step : State → Key → Outcome) (s : State) : Key → Outcome
  | .deleteCharEof => .cancel
  | key => step s key

/-- A wrong transition: `step`, but Enter creates what Enter on the row past those the query matches
would create, whichever row the cursor is on. The headline that the chooser creates only from its
create row is shown to reject it. -/
@[expose]
def createsAny (step : State → Key → Outcome) (matchCount : State → Nat) (s : State) : Key → Outcome
  | .accept =>
    match step { s with cursor := matchCount s } .accept with
    | .create target => .create target
    | _ => step s .accept
  | key => step s key

end Linger.Selector.Picker

namespace Linger.Selector

namespace Machine

/-- A wrong chooser: `Sel`, but every key attaches to `s`. The headline that the chooser attaches
only to a listed target is shown to reject it. -/
@[expose]
def fixed (Sel : Machine) : Machine := { Sel with step := fun _ _ => .attach "s" }

/-- A wrong chooser: `Sel`, but every key creates the empty target. The headline that the chooser
creates only a target that is not empty is shown to reject it. -/
@[expose]
def createsEmpty (Sel : Machine) : Machine := { Sel with step := fun _ _ => .create "" }

/-- A wrong chooser: `Sel`, but Enter creates from any row (`Picker.createsAny`). The headline
that the chooser creates only from its create row is shown to reject it. -/
@[expose]
def createsAny (Sel : Machine) : Machine :=
  { Sel with step := Picker.createsAny Sel.step Sel.matchCount }

/-- A wrong chooser: `Sel`, but Ctrl-D ends the visit whatever the query holds
(`Picker.eofCancels`). The headline that Ctrl-D ends a visit only on an empty query is shown to
reject it. -/
@[expose]
def eofCancels (Sel : Machine) : Machine := { Sel with step := Picker.eofCancels Sel.step }

/-- A wrong chooser: `Sel`, but every key ends the visit without a choice. The headline that every
other key but Enter and the cancel key keeps the visit going is shown to reject it. -/
@[expose]
def cancelling (Sel : Machine) : Machine := { Sel with step := fun _ _ => .cancel }

/-- A wrong chooser: `Sel`, with its moves clamped (`Picker.clamped`). The headline that the moves
cycle is shown to reject it. -/
@[expose]
def clamped (Sel : Machine) : Machine := { Sel with step := Picker.clamped Sel.step }

/-- A wrong chooser: `Sel`, but the count of the rows a query matches is the query's length. The
headline that typing a character never makes the query match more rows is shown to reject it. -/
@[expose]
def queryLength (Sel : Machine) : Machine := { Sel with matchCount := fun s => s.query.length }

/-- A wrong chooser: `Sel`, but a later listing takes the order it is given, whether it sorts again
or not. The headline that a relisting keeps the order of the rows still listed is shown to reject
it. -/
@[expose]
def resorting (Sel : Machine) : Machine :=
  { Sel with
    relist := fun s _ ordered descriptions =>
      { s with
        candidates := ordered, descriptions } }

/-- A wrong chooser: `Sel`, but its first listing puts the cursor on the first row, whatever it
returns to. The headline that entering puts the cursor on the focus is shown to reject it. -/
@[expose]
def toTop (Sel : Machine) : Machine :=
  { Sel with
    enter := fun s _ _ ordered descriptions =>
      { s with
        candidates := ordered, descriptions, cursor := 0 } }

/-- A wrong chooser: `Sel`, but an update that clears the screen and paints every row. The
headline that an update costs no more than the rows that changed is shown to reject it. -/
@[expose]
def repaintsAll (Sel : Machine) : Machine :=
  { Sel with
    update := fun _ after =>
      [0x1B, 0x5B, 0x48, 0x1B, 0x5B, 0x32, 0x4A] ++ (after.intersperse [0x0D, 0x0A]).flatten }

/-- A wrong chooser: `Sel`, but remote rows due after every event. The headline that a listing
queries remote hosts only when they are due is shown to reject it. -/
@[expose]
def polling (Sel : Machine) : Machine := { Sel with fetch := fun _ _ => true }

/-- A wrong chooser: `Sel`, but one that reads a list of its own (`Picker.ownList`), whatever the
listing it runs prints. The headline that the chooser reads the targets and fields `ls --porcelain`
prints is shown to reject it. -/
@[expose]
def ownList (Sel : Machine) : Machine := { Sel with parseSnapshot := Picker.ownList }

/-- A wrong chooser: `Sel`, but a later listing shows every row as it read it, so a live target
whose daemon did not answer it shows no answer, `?`, with no attention, and a sort moves it below
the rows that answered. The headline that each view changes only when its meaning does is shown to
reject it. -/
@[expose]
def unheld (Sel : Machine) : Machine := { Sel with hold := fun _ incoming _ => incoming }

/-- A wrong chooser: `Sel`, but each frame first resets the terminal (`ESC c`) to clear it, then
paints what `Sel` paints. The headline that each frame a chooser paints is clean is shown to reject
it. -/
@[expose]
def resetFrames (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded withColor savedTmux remoteAge cols rows =>
      [0x1B, 0x63] ++ Sel.frame s snapshot statusOf loaded withColor savedTmux remoteAge cols rows }

/-- A wrong chooser: `Sel`, but each update first resets the terminal (`ESC c`), then paints what
`Sel` paints. The headline that an update to clean rows is clean is shown to reject it. -/
@[expose]
def resetUpdates (Sel : Machine) : Machine :=
  { Sel with update := fun before after => [0x1B, 0x63] ++ Sel.update before after }

/-- A wrong chooser: `Sel`, but it takes the terminal by resetting it (`ESC c`). The headline that
what a chooser writes as it takes the terminal is clean is shown to reject it. -/
@[expose]
def resetOnEnter (Sel : Machine) : Machine := { Sel with enterAnsi := [0x1B, 0x63] }

/-- A wrong chooser: `Sel`, but it gives the terminal back by resetting it (`ESC c`), which also
erases what the terminal showed before the chooser took it. The headline that what a chooser
writes as it gives the terminal back is clean is shown to reject it. -/
@[expose]
def resetOnExit (Sel : Machine) : Machine := { Sel with exitAnsi := [0x1B, 0x63] }

/-- A wrong chooser: `Sel`, but each row of a frame first erases its line (`ESC [ 2 K`), then
paints what `Sel` paints. The headline that each row of a frame a chooser holds is clean is shown
to reject it. -/
@[expose]
def erasesRows (Sel : Machine) : Machine :=
  { Sel with
    frameRows := fun s snapshot statusOf loaded withColor savedTmux remoteAge cols rows =>
      (Sel.frameRows s snapshot statusOf loaded withColor savedTmux remoteAge cols rows).map
        ([0x1B, 0x5B, 0x32, 0x4B] ++ ·) }

end Machine

end Linger.Selector
