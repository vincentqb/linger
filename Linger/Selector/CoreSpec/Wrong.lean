module

public import Linger.Selector.CoreSpec
public import Linger.Display.CoreSpec.Wrong
public import Terminal.CoreSpec.Wrong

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

/-- A wrong transition: a chooser on which no key does anything but Ctrl-D, which ends the visit on
an empty query and otherwise leaves the state as it is, as the headline asks of it. The headline
that each key does what fzf's and readline's keys do is shown to reject it. -/
@[expose]
def inert (s : State) : Key → Outcome
  | .deleteCharEof => if s.query = "" then .cancel else .stay s
  | _ => .stay s

/-- A wrong transition: `step`, but no character reaches the query, so typing filters nothing. The
headline that each key does what fzf's and readline's keys do is shown to reject it. -/
@[expose]
def deaf (step : State → Key → Outcome) (s : State) : Key → Outcome
  | .text _ => .stay s
  | key => step s key

/-- A wrong listing: `relist`, but it turns creation off, and puts the cursor on the row of the
target it was on while the rows it leaves still hold it, and otherwise where it was, within those
rows, as a relisting does. The headline that a relisting keeps whether the chooser offers creation
is shown to reject it. -/
@[expose]
def readOnly (relist : State → Bool → List String → List (String × String) → State) (s : State)
    (resort : Bool) (ordered : List String) (descriptions : List (String × String)) : State :=
  { relist s resort ordered descriptions with
    allowCreate := false
    cursor :=
      ((rows { relist s resort ordered descriptions with allowCreate := false }).findIdx?
            fun item => some item.target == ((rows s)[s.cursor]?).map Item.target).getD
        (min s.cursor
          ((rows { relist s resort ordered descriptions with allowCreate := false }).length - 1)) }

/-- A wrong binding: `keyOf`, but Ctrl-C accepts, attaching to the selected row, where fzf's
Ctrl-C, as a shell's, cancels. The headline that each key a person presses requests the action a
line editor and fzf bind it to is shown to reject it. -/
@[expose]
def ctrlCAccepts (keyOf : Input.Key → Option Key) : Input.Key → Option Key
  | .control 3 => some .accept
  | key => keyOf key

/-- A wrong binding: `keyOf`, but Ctrl-D cancels whatever the query holds, where a line editor's
and fzf's Ctrl-D end the input only on an empty line and otherwise delete the character under the
cursor. The headline that each key a person presses requests the action a line editor and fzf bind
it to is shown to reject it. -/
@[expose]
def ctrlDCancels (keyOf : Input.Key → Option Key) : Input.Key → Option Key
  | .control 4 => some .cancel
  | key => keyOf key

/-- Bytes with each reset to reverse video, `ESC [ 0 ; 7 m`, written as the reset alone,
`ESC [ 0 m`. -/
@[expose]
def unreverse : List UInt8 → List UInt8
  | 0x1B :: 0x5B :: 0x30 :: 0x3B :: 0x37 :: 0x6D :: rest =>
    0x1B :: 0x5B :: 0x30 :: 0x6D :: unreverse rest
  | byte :: rest => byte :: unreverse rest
  | [] => []

/-- Bytes with the underline that follows a reset left out: `ESC [ 0 ; 4 m` written as the reset
alone, `ESC [ 0 m`, and `ESC [ 0 ; 4 ;` as `ESC [ 0 ;`, the attributes after it kept. -/
@[expose]
def ununderline : List UInt8 → List UInt8
  | 0x1B :: 0x5B :: 0x30 :: 0x3B :: 0x34 :: 0x6D :: rest =>
    0x1B :: 0x5B :: 0x30 :: 0x6D :: ununderline rest
  | 0x1B :: 0x5B :: 0x30 :: 0x3B :: 0x34 :: 0x3B :: rest =>
    0x1B :: 0x5B :: 0x30 :: 0x3B :: ununderline rest
  | byte :: rest => byte :: ununderline rest
  | [] => []

/-- Bytes with each reset, `ESC [ 0 m`, written as a reset to the underline, `ESC [ 0 ; 4 m`. -/
@[expose]
def underlineAll : List UInt8 → List UInt8
  | 0x1B :: 0x5B :: 0x30 :: 0x6D :: rest =>
    0x1B :: 0x5B :: 0x30 :: 0x3B :: 0x34 :: 0x6D :: underlineAll rest
  | byte :: rest => byte :: underlineAll rest
  | [] => []

/-- Bytes with the underline's colour set to the palette's entry 1, `ESC [ 58 ; 5 ; 1 m`, after
each SGR, as a scan of control sequences finds them from `state`: 0 between them, 1 after an ESC
and 2 within a control sequence, `ESC [`, up to its final byte, `@` to `~`. -/
@[expose]
def colourUnderline : Nat → List UInt8 → List UInt8
  | _, [] => []
  | state, b :: rest =>
    if state = 2 ∧ 0x40 ≤ b then
      b ::
        ((if b = 0x6D then [0x1B, 0x5B, 0x35, 0x38, 0x3B, 0x35, 0x3B, 0x31, 0x6D] else []) ++
          colourUnderline 0 rest)
    else
      b ::
        colourUnderline
          (if b = 0x1B then 1 else if state = 1 ∧ b = 0x5B then 2 else if state = 2 then 2 else 0)
          rest

/-- Bytes with a ninth combining acute accent (U+0301, `CC 81`) after each run of eight, of `run`,
the accents just before them. -/
@[expose]
def overflowMarks : Nat → List UInt8 → List UInt8
  | run, 0xCC :: 0x81 :: rest =>
    0xCC :: 0x81 :: ((if run = 7 then [0xCC, 0x81] else []) ++ overflowMarks (run + 1) rest)
  | _, byte :: rest => byte :: overflowMarks 0 rest
  | _, [] => []

/-- A record with its name alone, or the record itself when it names none. -/
@[expose]
def nameAlone (record : List (String × String)) : List (String × String) :=
  (record.lookup "name").elim record fun name => [("name", name)]

/-- A snapshot whose records keep their names alone when it is laid out, as each snapshot the
chooser's runtime draws is, and the snapshot itself when it is not, as one a listing's text gives
is not. -/
@[expose]
def namesAlone (snapshot : Snapshot) : Snapshot :=
  { snapshot with
    records := if snapshot.layout.isSome then snapshot.records.map nameAlone else snapshot.records }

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

/-- A wrong chooser: `Sel`, but what Enter creates folded to lower case, as the matcher folds the
query, so that a query that differs from a listed target only in case creates that target again.
The headline that the chooser creates only a target that is not listed is shown to reject it. -/
@[expose]
def createsFolded (Sel : Machine) : Machine :=
  { Sel with
    step := fun s key =>
      match Sel.step s key with
      | .create target => .create (target.map Char.toLower)
      | outcome => outcome }

/-- A wrong chooser: `Sel`, but Enter on a query that matches no row creates the query as typed,
without the create row's check that a command takes it as a name. The headline that the chooser
creates only a name a command takes is shown to reject it. -/
@[expose]
def createsUnmatched (Sel : Machine) : Machine :=
  { Sel with
    step := fun s key =>
      match key with
      | .accept =>
        if
            s.allowCreate && s.cursor == 0 && Sel.matchCount s == 0 && s.query != "" &&
              !s.candidates.contains s.query then
          .create s.query
        else Sel.step s .accept
      | key => Sel.step s key }

/-- A wrong chooser: `Sel`, but Ctrl-D ends the visit whatever the query holds
(`Picker.eofCancels`). The headline that Ctrl-D ends a visit only on an empty query is shown to
reject it. -/
@[expose]
def eofCancels (Sel : Machine) : Machine := { Sel with step := Picker.eofCancels Sel.step }

/-- A wrong chooser: `Sel`, but every key ends the visit without a choice. The headline that every
other key but Enter and the cancel key keeps the visit going is shown to reject it. -/
@[expose]
def cancelling (Sel : Machine) : Machine := { Sel with step := fun _ _ => .cancel }

/-- A wrong chooser: `Sel`, but the cancel key acts on the selected row as Enter does, so that Esc
on the create row creates the session. The headline that the chooser creates only on Enter is
shown to reject it. -/
@[expose]
def cancelAccepts (Sel : Machine) : Machine :=
  { Sel with
    step := fun s key =>
      match key with
      | .cancel => Sel.step s .accept
      | key => Sel.step s key }

/-- A wrong chooser: `Sel`, with its moves clamped (`Picker.clamped`). The headline that the moves
cycle is shown to reject it. -/
@[expose]
def clamped (Sel : Machine) : Machine := { Sel with step := Picker.clamped Sel.step }

/-- A wrong chooser: `Sel`, but up a step back that stops at the first row, while down still
cycles. The headline that up moves around the rows as a cycle is shown to reject it. -/
@[expose]
def upStops (Sel : Machine) : Machine :=
  { Sel with
    step := fun s key =>
      match key with
      | .up => .stay { s with cursor := s.cursor - 1 }
      | key => Sel.step s key }

/-- A wrong chooser: `Sel`, but no key does anything but Ctrl-D, which ends the visit on an empty
query (`Picker.inert`). The headline that each key does what fzf's and readline's keys do is shown
to reject it. -/
@[expose]
def inert (Sel : Machine) : Machine := { Sel with step := Picker.inert }

/-- A wrong chooser: `Sel`, but no character reaches the query (`Picker.deaf`). The headline that
each key does what fzf's and readline's keys do is shown to reject it. -/
@[expose]
def deaf (Sel : Machine) : Machine := { Sel with step := Picker.deaf Sel.step }

/-- A wrong chooser: `Sel`, but the count of the rows a query matches is the query's length. The
headline that typing a character never makes the query match more rows is shown to reject it. -/
@[expose]
def queryLength (Sel : Machine) : Machine := { Sel with matchCount := fun s => s.query.length }

/-- A wrong chooser: `Sel`, but the count of the rows a query matches is where the cursor is, so
that the cursor is always on the create row's place and the count never grows. The headline that
the count is how many listed targets the query finds is shown to reject it. -/
@[expose]
def cursorCount (Sel : Machine) : Machine := { Sel with matchCount := fun s => s.cursor }

/-- A wrong chooser: `Sel`, but a later listing takes the order it is given, whether it sorts again
or not. The headline that a relisting keeps the order of the rows still listed is shown to reject
it. -/
@[expose]
def resorting (Sel : Machine) : Machine :=
  { Sel with
    relist := fun s _ ordered descriptions =>
      { s with
        candidates := ordered, descriptions } }

/-- A wrong chooser: `Sel`, but a later listing starts the visit afresh, which drops the query the
person typed. The headline that a relisting keeps the query is shown to reject it. -/
@[expose]
def relistClears (Sel : Machine) : Machine :=
  { Sel with
    relist := fun s resort ordered descriptions =>
      { Sel.relist s resort ordered descriptions with query := "" } }

/-- A wrong chooser: `Sel`, but a later listing keeps the descriptions the visit had, so that a
changed description never shows and the query matches what a session no longer says. The headline
that a relisting takes the descriptions it is given is shown to reject it. -/
@[expose]
def staleDescriptions (Sel : Machine) : Machine :=
  { Sel with relist := fun s resort ordered _ => Sel.relist s resort ordered s.descriptions }

/-- A wrong chooser: `Sel`, but every later listing puts the cursor on the first row, wherever the
person moved it. The headline that a relisting keeps the cursor on the row of its target is shown
to reject it. -/
@[expose]
def relistsTop (Sel : Machine) : Machine :=
  { Sel with
    relist := fun s resort ordered descriptions =>
      { Sel.relist s resort ordered descriptions with cursor := 0 } }

/-- A wrong chooser: `Sel`, but every later listing turns creation off (`Picker.readOnly`), so that
after the next listing the visit offers no create row and its header says it is read-only. The
headline that a relisting keeps whether the chooser offers creation is shown to reject it. -/
@[expose]
def relistsReadOnly (Sel : Machine) : Machine := { Sel with relist := Picker.readOnly Sel.relist }

/-- A wrong chooser: `Sel`, but its first listing in the order the listing gives, whatever order
the view it returns from showed. The headline that entering keeps the order shown is shown to
reject it. -/
@[expose]
def listedOrder (Sel : Machine) : Machine :=
  { Sel with
    enter := fun s _ focus ordered descriptions => Sel.enter s ordered focus ordered descriptions }

/-- A wrong chooser: `Sel`, but its first listing starts the visit afresh, which drops what the
person typed while the listing ran. The headline that entering keeps the query is shown to reject
it. -/
@[expose]
def enterClears (Sel : Machine) : Machine :=
  { Sel with
    enter := fun s shown focus ordered descriptions =>
      { Sel.enter s shown focus ordered descriptions with query := "" } }

/-- A wrong chooser: `Sel`, but its first listing puts the cursor on the focus whatever the person
typed while the listing ran, as though the query were empty. The headline that entering puts the
cursor on the first row unless the query is empty and the focus is listed is shown to reject
it. -/
@[expose]
def focusAlways (Sel : Machine) : Machine :=
  { Sel with
    enter := fun s shown focus ordered descriptions =>
      { Sel.enter { s with query := "" } shown focus ordered descriptions with query := s.query } }

/-- A wrong chooser: `Sel`, but its first listing puts the cursor on the first row, whatever it
returns to. The headline that entering puts the cursor on the focus is shown to reject it. -/
@[expose]
def toTop (Sel : Machine) : Machine :=
  { Sel with
    enter := fun s _ _ ordered descriptions =>
      { s with
        candidates := ordered, descriptions, cursor := 0 } }

/-- A wrong chooser: `Sel`, but its first listing keeps no description, so that until a later
listing the query finds no target by its description. The headline that entering takes the
descriptions it is given is shown to reject it. -/
@[expose]
def undescribed (Sel : Machine) : Machine :=
  { Sel with enter := fun s shown focus ordered _ => Sel.enter s shown focus ordered [] }

/-- A wrong chooser: `Sel`, but its first listing turns creation off, so that typing a new name
never shows a create row. The headline that entering keeps whether the chooser offers creation is
shown to reject it. -/
@[expose]
def entersReadOnly (Sel : Machine) : Machine :=
  { Sel with
    enter := fun s shown focus ordered descriptions =>
      { Sel.enter s shown focus ordered descriptions with allowCreate := false } }

/-- A wrong chooser: `Sel`, but an update that clears the screen and paints every row. The
headline that an update costs no more than the rows that changed is shown to reject it. -/
@[expose]
def repaintsAll (Sel : Machine) : Machine :=
  { Sel with
    update := fun _ after =>
      [0x1B, 0x5B, 0x48, 0x1B, 0x5B, 0x32, 0x4A] ++ (after.intersperse [0x0D, 0x0A]).flatten }

/-- A wrong chooser: `Sel`, but an update that compares the new frame's rows with themselves, as
though the terminal already showed them, so that it finds no row that changed and writes nothing.
The headline that an update brings a terminal from one frame to the next is shown to reject it. -/
@[expose]
def selfUpdate (Sel : Machine) : Machine :=
  { Sel with update := fun _ after => Sel.update after after }

/-- A wrong chooser: `Sel`, but an update that forgets the frame before it and paints every row in
place, as though the terminal showed nothing. The headline that an update leaves each row the two
frames share as it was is shown to reject it. -/
@[expose]
def forgetsFrame (Sel : Machine) : Machine :=
  { Sel with update := fun _ after => Sel.update [] after }

/-- A wrong chooser: `Sel`, but a frame that writes its paint twice, which leaves a terminal showing
what one paint shows. The headline that a frame is an SGR 0, the cursor's home and its rows' paints
is shown to reject it. -/
@[expose]
def framedTwice (Sel : Machine) : Machine :=
  { Sel with
    frame := fun state snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      Sel.frame state snapshot statusOf loaded paint savedTmux remoteAge cols rows ++
        Sel.frame state snapshot statusOf loaded paint savedTmux remoteAge cols rows }

/-- A wrong chooser: `Sel`, but rows whose paints each begin with a second SGR 0, which an update
writes before each row that changed. The headline that the rows an update compares are a frame's
paints, each after one SGR 0, is shown to reject it. -/
@[expose]
def paddedRows (Sel : Machine) : Machine :=
  { Sel with
    frameRows := fun state snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Sel.frameRows state snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
        (Terminal.Vt.Ref.csi [0] 0x6D ++ ·) }

/-- A wrong chooser: `Sel`, but rows whose paints each begin with a second SGR 0, in its frames as
in the rows an update compares: a frame is an SGR 0, the cursor's home and those paints, CR LF
between them. The headline that each row a frame paints is the renderer's paint of the row it
shows is shown to reject it. -/
@[expose]
def paddedPaints (Sel : Machine) : Machine :=
  { Sel with
    frameRows := fun state snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Sel.frameRows state snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
        (Terminal.Vt.Ref.csi [0] 0x6D ++ ·)
    frame := fun state snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      Terminal.Vt.Ref.csi [0] 0x6D ++ Terminal.Vt.Ref.csi [] 0x48 ++
        ((Sel.frameRows state snapshot statusOf loaded paint savedTmux remoteAge cols
                rows).intersperse
            [0x0D, 0x0A]).flatten }

/-- A wrong chooser: `Sel`, but a frame that writes nothing on a terminal of a size the emulator
never has, none or more than 1000 columns or rows, as a terminal may report its size to the
runtime. The headline that each frame is the renderer's paints of the rows it shows, at every size,
is shown to reject it. -/
@[expose]
def unsized (Sel : Machine) : Machine :=
  { Sel with
    frame := fun state snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      if 1 ≤ cols ∧ cols ≤ 1000 ∧ 1 ≤ rows ∧ rows ≤ 1000 then
        Sel.frame state snapshot statusOf loaded paint savedTmux remoteAge cols rows
      else [] }

/-- A wrong chooser: `Sel`, but a frame that first leaves the alternate screen (`CSI ? 1049 l`) on
a terminal of a size the emulator never has, none or more than 1000 columns or rows, and so paints
over the screen the chooser took. The headline that each frame is the renderer's paints of the
rows it shows, at every size, is shown to reject it. -/
@[expose]
def leavesAlt (Sel : Machine) : Machine :=
  { Sel with
    frame := fun state snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      if 1 ≤ cols ∧ cols ≤ 1000 ∧ 1 ≤ rows ∧ rows ≤ 1000 then
        Sel.frame state snapshot statusOf loaded paint savedTmux remoteAge cols rows
      else
        (Terminal.Vt.Ref.Seq.set .alt false).bytes ++
          Sel.frame state snapshot statusOf loaded paint savedTmux remoteAge cols rows }

/-- A wrong chooser: `Sel`, but an update that moves to each row that changed with `CSI y H`, CUP
with its column left to the default, before the row. The headline that an update writes a CUP to
each row that changed, `CSI y ; 1 H`, and the row is shown to reject it. -/
@[expose]
def cupShort (Sel : Machine) : Machine :=
  { Sel with
    update := fun before after =>
      ((List.range after.length).map fun y =>
          if before[y]? = after[y]? then []
          else Terminal.Vt.Ref.csi [y + 1] 0x48 ++ after[y]?.getD []).flatten }

/-- A wrong chooser: `Sel`, but an update to more than 1000 rows, more than the emulator ever has
and as many as a terminal may report to the runtime, writes nothing. The headline that an update
writes a CUP to each row that changed and the row is shown to reject it. -/
@[expose]
def tallUpdate (Sel : Machine) : Machine :=
  { Sel with
    update := fun before after => if after.length ≤ 1000 then Sel.update before after else [] }

/-- A wrong chooser: `Sel`, but one that reads each row of a laid-out snapshot, as each one the
runtime draws is, from its record's name alone (`Picker.namesAlone`), so that it shows each listed
target with no status, `?`, and none of its fields, though its record holds them, in its frames,
in the rows its updates compare and in the rows it keeps for a target a listing found no answer
for. It reads a snapshot a listing's text gives, which lays out none, as `Sel` does. The headline
that each row a frame shows is the one of its record is shown to reject it. -/
@[expose]
def namesOnly (Sel : Machine) : Machine :=
  { Sel with
    frame := fun state snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      Sel.frame state (Picker.namesAlone snapshot) statusOf loaded paint savedTmux remoteAge cols
        rows
    frameRows := fun state snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      Sel.frameRows state (Picker.namesAlone snapshot) statusOf loaded paint savedTmux remoteAge
        cols rows
    row := fun snapshot target => Sel.row (Picker.namesAlone snapshot) target
    hold := fun previous incoming status => Sel.hold (Picker.namesAlone previous) incoming status }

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
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      [0x1B, 0x63] ++ Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows }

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

/-- A wrong chooser: `Sel`, but it takes the terminal writing nothing, so that it draws over the
shell's screen, with the cursor shown and pastes unbracketed. The headline that the chooser takes
the terminal with the standard sequences that say so is shown to reject it. -/
@[expose]
def drawsOver (Sel : Machine) : Machine := { Sel with enterAnsi := [] }

/-- A wrong chooser: `Sel`, but it takes the terminal as linger did before it designated ASCII
there: it switches to the alternate screen, hides the cursor and turns bracketed paste on, and
keeps the character sets a program left in G0 and G1, so that on a terminal a program left in DEC
Special Graphics it draws the lowercase letters of its rows as that set's lines and symbols. The
headline that each frame shows what the chooser's state says on the terminals its takeover readies
is shown to reject it. -/
@[expose]
def charsetsKept (Sel : Machine) : Machine :=
  { Sel with
    enterAnsi :=
      ([.set .alt true, .set .cursor false, .set .paste true] : List Terminal.Vt.Ref.Seq).flatMap
        Terminal.Vt.Ref.Seq.bytes }

/-- A wrong chooser: `Sel`, but it takes the terminal as linger did before it set the scroll region
there: it switches to the alternate screen, designates ASCII in G0 and G1 and shifts G0 in, hides
the cursor and turns bracketed paste on, and keeps the scroll region a program left, which DECSET
1049 keeps, as xterm 414 and tmux 3.8 do, so that a line feed at the bottom of a region smaller
than the screen scrolls the frame's rows away. The headline that each frame shows what the
chooser's state says on the terminals its takeover readies is shown to reject it. -/
@[expose]
def regionKept (Sel : Machine) : Machine :=
  { Sel with
    enterAnsi :=
      ([.set .alt true, .designate false false, .designate true false, .shift false,
              .set .cursor false, .set .paste true] :
            List Terminal.Vt.Ref.Seq).flatMap
        Terminal.Vt.Ref.Seq.bytes }

/-- A wrong chooser: `Sel`, but it takes the terminal as linger did before it wrote the scroll
region with no parameters: it makes the whole screen the region with `CSI 0 ; 0 r`, which xterm
reads as the defaults and tmux 3.8 reads as a bottom of 1, refusing the region, so that there the
chooser keeps a region a program left on the alternate screen. The headline that the chooser takes
the terminal with the standard sequences that say so is shown to reject it. -/
@[expose]
def zeroRegion (Sel : Machine) : Machine :=
  { Sel with
    enterAnsi :=
      Terminal.Vt.Ref.Seq.bytes (.set .alt true) ++ Terminal.Vt.Ref.csi [0, 0] 0x72 ++
        ([.designate false false, .designate true false, .shift false, .set .cursor false,
                .set .paste true] :
              List Terminal.Vt.Ref.Seq).flatMap
          Terminal.Vt.Ref.Seq.bytes }

/-- A wrong chooser: `Sel`, but it takes the terminal with the takeover's writes without the write
of the reset `r` (`Terminal.Render.Reset.without`): without the end of a hyperlink, so that a
hyperlink a program left open links the rows it draws, or without the left and right margins off,
so that margins a program left confine them. The headline that the chooser takes the terminal
with the standard sequences that say so is shown to reject both. -/
@[expose]
def takesWithout (r : Terminal.Render.Reset) (Sel : Machine) : Machine :=
  { Sel with
    enterAnsi := (r.without Linger.Selector.Picker.takeover).flatMap Terminal.Render.Write.bytes }

/-- A wrong chooser: `Sel`, but it takes the terminal without returning xterm's modifyOtherKeys to
the resource the person set (`CSI > 4 m`), so that where a program set it, a key with a modifier
arrives in the chooser, and in the shell it gives the terminal back to, as a sequence the person
did not set the terminal to send. The headline that the chooser quiets the keys where it draws and
where it took the terminal is shown to reject it. -/
@[expose]
def modifyKept (Sel : Machine) : Machine :=
  { Sel with
    enterAnsi :=
      (Terminal.Render.inputOff ++
              Terminal.Keys.pop :: .csi true [1049] [] 0x68 :: Terminal.Keys.pop :: Picker.canvas :
            List Terminal.Render.Write).flatMap
        Terminal.Render.Write.bytes }

/-- A wrong chooser: `Sel`, but it takes the terminal without popping kitty's keyboard flags on the
screen it took (`CSI < 99 u` before DECSET 1049), so that where a program left flags pushed there,
the keys arrive encoded on that screen once the chooser gives it back. The headline that the
chooser quiets the keys where it draws and where it took the terminal is shown to reject it. -/
@[expose]
def takenFlagsKept (Sel : Machine) : Machine :=
  { Sel with
    enterAnsi :=
      (Terminal.Render.inputOff ++
              Terminal.Keys.reset ::
                .csi true [1049] [] 0x68 :: Terminal.Keys.pop :: Picker.canvas :
            List Terminal.Render.Write).flatMap
        Terminal.Render.Write.bytes }

/-- A wrong chooser: `Sel`, but it takes the terminal without popping kitty's keyboard flags on the
alternate screen it draws on (`CSI < 99 u` after DECSET 1049), where kitty keeps a stack of its
own, so that where a program left flags pushed there, the keys arrive in the chooser encoded. The
headline that the chooser quiets the keys where it draws and where it took the terminal is shown
to reject it. -/
@[expose]
def shownFlagsKept (Sel : Machine) : Machine :=
  { Sel with
    enterAnsi :=
      (Terminal.Render.inputQuiet ++ .csi true [1049] [] 0x68 :: Picker.canvas :
            List Terminal.Render.Write).flatMap
        Terminal.Render.Write.bytes }

/-- A wrong chooser: `Sel`, but it gives the terminal back writing nothing, which leaves the
terminal on the alternate screen, its cursor hidden and bracketed paste on. The headline that the
chooser gives the terminal back with the standard sequences that say so is shown to reject it. -/
@[expose]
def keepsScreen (Sel : Machine) : Machine := { Sel with exitAnsi := [] }

/-- A wrong chooser: `Sel`, but it binds no key a person presses to an action, so that no key does
anything and only a signal ends a visit. The headline that each key a person presses requests the
action a line editor and fzf bind it to is shown to reject it. -/
@[expose]
def unbound (Sel : Machine) : Machine := { Sel with keyOf := fun _ => none }

/-- A wrong chooser: `Sel`, but Ctrl-C accepts (`Picker.ctrlCAccepts`). The headline that each key
a person presses requests the action a line editor and fzf bind it to is shown to reject it. -/
@[expose]
def ctrlCAccepts (Sel : Machine) : Machine := { Sel with keyOf := Picker.ctrlCAccepts Sel.keyOf }

/-- A wrong chooser: `Sel`, but Ctrl-D cancels whatever the query holds (`Picker.ctrlDCancels`).
The headline that each key a person presses requests the action a line editor and fzf bind it to
is shown to reject it. -/
@[expose]
def ctrlDCancels (Sel : Machine) : Machine := { Sel with keyOf := Picker.ctrlDCancels Sel.keyOf }

/-- A wrong chooser: `Sel`, but each row of a frame first erases its line (`ESC [ 2 K`), then
paints what `Sel` paints. The headline that each row of a frame a chooser holds is clean is shown
to reject it. -/
@[expose]
def erasesRows (Sel : Machine) : Machine :=
  { Sel with
    frameRows := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
        ([0x1B, 0x5B, 0x32, 0x4B] ++ ·) }

/-- A wrong chooser: `Sel`, but it paints nothing, neither a frame nor any of its rows, so that it
opens on a blank screen. The headline that each frame shows what the chooser's state says is shown
to reject it. -/
@[expose]
def blank (Sel : Machine) : Machine :=
  { Sel with
    frame := fun _ _ _ _ _ _ _ _ _ => []
    frameRows := fun _ _ _ _ _ _ _ _ _ => [] }

/-- A wrong chooser: `Sel`, but each frame and its rows paint the state as though its query were
empty, so that what the person types never shows. The headline that each frame shows what the
chooser's state says is shown to reject it. -/
@[expose]
def hidesQuery (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s => Sel.frame { s with query := "" }
    frameRows := fun s => Sel.frameRows { s with query := "" } }

/-- A wrong chooser: `Sel`, but each frame and its rows paint the state with each bidirectional
control of its query as U+2060 WORD JOINER, which takes no column, so that a typed U+202E shows, as
the chooser showed it before it drew a bidirectional control as `?`, as a character of no width
joined to the cell before it. The headline that each frame shows what the chooser's state says is
shown to reject it. -/
@[expose]
def bidiShown (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s =>
      Sel.frame
        { s with
          query :=
            String.ofList
              (s.query.toList.map fun c => if Target.Name.bidiControl c then '\u2060' else c) }
    frameRows := fun s =>
      Sel.frameRows
        { s with
          query :=
            String.ofList
              (s.query.toList.map fun c => if Target.Name.bidiControl c then '\u2060' else c) } }

/-- A wrong chooser: `Sel`, but each frame and its rows paint the state as though its cursor were on
the first row, so that a move never shows. The headline that each frame shows what the chooser's
state says is shown to reject it. -/
@[expose]
def fixedCursor (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s => Sel.frame { s with cursor := 0 }
    frameRows := fun s => Sel.frameRows { s with cursor := 0 } }

/-- A wrong chooser: `Sel`, but each frame and its rows are painted in color whatever the caller
says, as though NO_COLOR never turned it off. The headline that each frame shows what the chooser's
state says is shown to reject it. -/
@[expose]
def alwaysColors (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded _ savedTmux remoteAge cols rows =>
      Sel.frame s snapshot statusOf loaded .colors savedTmux remoteAge cols rows
    frameRows := fun s snapshot statusOf loaded _ savedTmux remoteAge cols rows =>
      Sel.frameRows s snapshot statusOf loaded .colors savedTmux remoteAge cols rows }

/-- A wrong chooser: `Sel`, but no frame and none of its rows is painted in color, whatever the
caller says, each badge's style painted without its colours as though NO_COLOR always asked for
none. The headline that each frame shows what the chooser's state says is shown to reject it. -/
@[expose]
def neverColors (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded _ savedTmux remoteAge cols rows =>
      Sel.frame s snapshot statusOf loaded .attributes savedTmux remoteAge cols rows
    frameRows := fun s snapshot statusOf loaded _ savedTmux remoteAge cols rows =>
      Sel.frameRows s snapshot statusOf loaded .attributes savedTmux remoteAge cols rows }

/-- A wrong chooser: `Sel`, but where NO_COLOR asks for no colour each frame and its rows paint
their badges in no style, as though the terminal took no escape sequences, so that the idle state's
faint goes with the colours. The headline that each frame shows what the chooser's state says is
shown to reject it. -/
@[expose]
def faintless (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      Sel.frame s snapshot statusOf loaded (if paint = .attributes then .plain else paint) savedTmux
        remoteAge cols rows
    frameRows := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      Sel.frameRows s snapshot statusOf loaded (if paint = .attributes then .plain else paint)
        savedTmux remoteAge cols rows }

/-- A wrong chooser: `Sel`, but each frame and its rows write a reset where they reset to reverse
video (`Picker.unreverse`), so that the row under the cursor shows as the others do. The headline
that each frame shows what the chooser's state says is shown to reject it. -/
@[expose]
def unreversed (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      Picker.unreverse (Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows)
    frameRows := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
        Picker.unreverse }

/-- A wrong chooser: `Sel`, but each frame and its rows leave out the underline that follows a
reset (`Picker.ununderline`), so that the characters the query matches show as the rest of their
row. The headline that each frame shows what the chooser's state says is shown to reject it. -/
@[expose]
def ununderlined (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      Picker.ununderline (Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows)
    frameRows := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
        Picker.ununderline }

/-- A wrong chooser: `Sel`, but each frame and its rows underline what follows each reset
(`Picker.underlineAll`), so that characters the query does not match show underlined. The headline
that each frame shows what the chooser's state says is shown to reject it. -/
@[expose]
def underlinesAll (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      Picker.underlineAll (Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows)
    frameRows := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
        Picker.underlineAll }

/-- A wrong chooser: `Sel`, but each frame first gives the cursor the terminal's default shape
(DECSCUSR 0, `Terminal.Vt.Ref.Seq.shape`), so that a visit forgets the shape a program chose. The
headline that each frame shows what the chooser's state says and keeps the rest of the terminal is
shown to reject it. -/
@[expose]
def shaped (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Terminal.Vt.Ref.Seq.shape 0).bytes ++
        Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows }

/-- A wrong chooser: `Sel`, but each frame first names the window `linger` (OSC 2), so that a frame
changes the window's title. The headline that each frame shows what the chooser's state says and
keeps the rest of the terminal is shown to reject it. -/
@[expose]
def titled (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Terminal.Vt.Ref.Seq.title false "linger").bytes ++
        Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows }

/-- A wrong chooser: `Sel`, but each frame first turns bracketed paste off (DECRST 2004), which the
chooser turns on as it takes the terminal, so that a paste after a frame reaches it as typed keys.
The headline that each frame shows what the chooser's state says and keeps the rest of the
terminal is shown to reject it. -/
@[expose]
def unpasted (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Terminal.Vt.Ref.Seq.set .paste false).bytes ++
        Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows }

/-- A wrong chooser: `Sel`, but each frame first shows the cursor (DECSET 25), which the chooser
hides as it takes the terminal. The headline that each frame shows what the chooser's state says
and keeps the rest of the terminal is shown to reject it. -/
@[expose]
def cursorShown (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Terminal.Vt.Ref.Seq.set .cursor true).bytes ++
        Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows }

/-- A wrong chooser: `Sel`, but each row of a frame ends by turning bracketed paste off (DECRST
2004), so that a paste after an update reaches the chooser as typed keys. The headline that each
frame shows what the chooser's state says and keeps the rest of the terminal is shown to reject
it. -/
@[expose]
def rowsUnpasted (Sel : Machine) : Machine :=
  { Sel with
    frameRows := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
        (· ++ (Terminal.Vt.Ref.Seq.set .paste false).bytes) }

/-- A wrong chooser: `Sel`, but each frame first posts a desktop notification, `linger` (OSC 9),
which changes nothing of the terminal's rest, so that each keystroke in the chooser notifies the
person. The headline that each frame shows what the chooser's state says, keeps the rest of the
terminal and writes only what draws is shown to reject it. -/
@[expose]
def notified (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Terminal.Stream.Token.osc "9;linger".toUTF8.data.toList true).bytes ++
        Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows }

/-- A wrong chooser: `Sel`, but each frame first stops the cursor's blinking (DECRST 12), a mode
the emulator does not record, so that a visit leaves a client's cursor steady. The headline that
each frame shows what the chooser's state says, keeps the rest of the terminal and writes only
what draws is shown to reject it. -/
@[expose]
def unblinked (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Terminal.Stream.Token.csi (some 0x3F) [12] 0x6C).bytes ++
        Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows }

/-- A wrong chooser: `Sel`, but each frame first begins a synchronized update (DECSET 2026) and
never ends it, so that a client that holds its screen until the update ends shows no frame. The
headline that each frame shows what the chooser's state says, keeps the rest of the terminal and
writes only what draws is shown to reject it. -/
@[expose]
def synced (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Terminal.Vt.Ref.Seq.set .sync true).bytes ++
        Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows }

/-- A wrong chooser: `Sel`, but each frame first rings the bell (BEL), so that each keystroke in
the chooser asks for the person. The headline that each frame shows what the chooser's state says,
keeps the rest of the terminal and writes only what draws is shown to reject it. -/
@[expose]
def belled (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      Terminal.Vt.Ref.Seq.bel.bytes ++
        Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows }

/-- A wrong chooser: `Sel`, but each frame first saves the cursor (DECSC, `ESC 7`), over the one
the chooser saved as it took the terminal (DECSET 1049), so that giving the terminal back puts the
cursor where a frame began and not where the program left it. The headline that each frame shows
what the chooser's state says, keeps the rest of the terminal and writes only what draws is shown
to reject it. -/
@[expose]
def saved (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      Terminal.Vt.Ref.Seq.decsc.bytes ++
        Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows }

/-- A wrong chooser: `Sel`, but each row of a frame ends by posting a desktop notification,
`linger` (OSC 9), so that each update notifies the person once for each row it repaints. The
headline that each frame shows what the chooser's state says, keeps the rest of the terminal and
writes only what draws is shown to reject it. -/
@[expose]
def rowsNotified (Sel : Machine) : Machine :=
  { Sel with
    frameRows := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
        (· ++ (Terminal.Stream.Token.osc "9;linger".toUTF8.data.toList true).bytes) }

/-- A wrong chooser: `Sel`, but each row of a frame sets the underline's colour after each SGR
(`Picker.colourUnderline`), which the emulator does not record, so that an update colours the
underline of the characters the query matches on a client that colours underlines. The headline
that each frame shows what the chooser's state says, keeps the rest of the terminal and writes only
what draws is shown to reject it. -/
@[expose]
def underlineColoured (Sel : Machine) : Machine :=
  { Sel with
    frameRows := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
        (Picker.colourUnderline 0) }

/-- A wrong chooser: `Sel`, but each row of a frame begins with a combining acute accent (U+0301),
which the emulator puts on the cell the row's first character then replaces, so that each update
writes a character that draws nothing, or that a client that kept it would draw on the row above.
The headline that each frame shows what the chooser's state says, keeps the rest of the terminal
and writes only what draws is shown to reject it. -/
@[expose]
def rowsMarked (Sel : Machine) : Machine :=
  { Sel with
    frameRows := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
        ((Terminal.Stream.Token.char '\u0301').bytes ++ ·) }

/-- A wrong chooser: `Sel`, but each row of a frame begins with RIGHT-TO-LEFT OVERRIDE (U+202E),
which the emulator puts on the cell the row's first character then replaces, so that each update
writes a character that draws nothing, or by which a client that kept it and applied it would
reorder the rest of the row. The headline that each frame shows what the chooser's state says,
keeps the rest of the terminal and writes only what draws is shown to reject it. -/
@[expose]
def rowsOverridden (Sel : Machine) : Machine :=
  { Sel with
    frameRows := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
        ((Terminal.Stream.Token.char '\u202E').bytes ++ ·) }

/-- A wrong chooser: `Sel`, but each row of a frame writes a ninth combining acute accent after
each run of eight (`Picker.overflowMarks`), which the emulator drops, so that an update draws nine
accents on a character on a client that keeps them. The headline that each frame shows what the
chooser's state says, keeps the rest of the terminal and writes only what draws is shown to reject
it. -/
@[expose]
def marksOverflowed (Sel : Machine) : Machine :=
  { Sel with
    frameRows := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
        (Picker.overflowMarks 0) }

/-- A wrong chooser: `Sel`, but each frame lays out a snapshot that holds no layout of its own with
each character as wide as `Display.Listing.summedWidth` says, summed
(`Display.Listing.layoutSummed`), the cells of a row as `cells` gives them, as the chooser laid its
rows out before it measured a text as the terminal's reference types it. The headline that each
frame shows what the chooser's state says is shown to reject it. -/
@[expose]
def summed (cells : List (String × String) → List String) (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot =>
      Sel.frame s
        { snapshot with
          layout :=
            some
              (snapshot.layout.getD
                (Display.Listing.layoutSummed cells (snapshot.candidates.map (Sel.row snapshot))
                  true)) }
    frameRows := fun s snapshot =>
      Sel.frameRows s
        { snapshot with
          layout :=
            some
              (snapshot.layout.getD
                (Display.Listing.layoutSummed cells (snapshot.candidates.map (Sel.row snapshot))
                  true)) } }

/-- A wrong chooser: `Sel`, failing on a listing that asked remote hosts and answered that one
listed nothing, as the chooser did when it took only a listing that answered `done`, so that one
sleeping host ended it. -/
@[expose]
def failsPartial (Sel : Machine) : Machine :=
  { Sel with takes := fun _ status => status == Linger.Os.Answer.standard .done }

/-- A wrong chooser: `Sel`, taking a listing whatever it answered, so that it shows a local
listing that failed as one that found no session. -/
@[expose]
def takesAny (Sel : Machine) : Machine := { Sel with takes := fun _ _ => true }

end Machine

end Linger.Selector
