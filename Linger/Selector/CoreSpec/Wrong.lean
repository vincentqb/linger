module

public import Linger.Selector.CoreSpec
public import Linger.Display.CoreSpec.Wrong
public import Terminal.CoreSpec.Wrong

public section

namespace Linger.Selector.Picker

@[expose]
def Item.listed : Item → Bool
  | .existing _ => true
  | .create _ => false

@[expose]
def clamped (step : State → Key → Outcome) (s : State) : Key → Outcome
  | .up => .stay { s with cursor := s.cursor - 1 }
  | .down =>
    match step { s with cursor := s.cursor + 1 } .accept with
    | .stay _ => .stay s
    | _ => .stay { s with cursor := s.cursor + 1 }
  | key => step s key

@[expose]
def ownList (_ : String) : Except String Snapshot :=
  .ok { candidates := ["mine"], records := [[("name", "mine")]] }

@[expose]
def eofCancels (step : State → Key → Outcome) (s : State) : Key → Outcome
  | .deleteCharEof => .cancel
  | key => step s key

@[expose]
def createsAny (step : State → Key → Outcome) (matchCount : State → Nat) (s : State) : Key → Outcome
  | .accept =>
    match step { s with cursor := matchCount s } .accept with
    | .create target => .create target
    | _ => step s .accept
  | key => step s key

@[expose]
def inert (s : State) : Key → Outcome
  | .deleteCharEof => if s.query = "" then .cancel else .stay s
  | _ => .stay s

@[expose]
def deaf (step : State → Key → Outcome) (s : State) : Key → Outcome
  | .text _ => .stay s
  | key => step s key

@[expose]
def readOnly (rows : State → List Item)
    (relist : State → Bool → List String → List (String × String) → State) (s : State)
    (resort : Bool) (ordered : List String) (descriptions : List (String × String)) : State :=
  { relist s resort ordered descriptions with
    allowCreate := false
    cursor :=
      ((rows { relist s resort ordered descriptions with allowCreate := false }).findIdx?
            fun item => some item.target == ((rows s)[s.cursor]?).map Item.target).getD
        (min s.cursor
          ((rows { relist s resort ordered descriptions with allowCreate := false }).length - 1)) }

@[expose]
def ctrlCAccepts (keyOf : Input.Key → Option Key) : Input.Key → Option Key
  | .control 3 => some .accept
  | key => keyOf key

@[expose]
def ctrlDCancels (keyOf : Input.Key → Option Key) : Input.Key → Option Key
  | .control 4 => some .cancel
  | key => keyOf key

@[expose]
def unreverse : List UInt8 → List UInt8
  | 0x1B :: 0x5B :: 0x30 :: 0x3B :: 0x37 :: 0x6D :: rest =>
    0x1B :: 0x5B :: 0x30 :: 0x6D :: unreverse rest
  | byte :: rest => byte :: unreverse rest
  | [] => []

@[expose]
def ununderline : List UInt8 → List UInt8
  | 0x1B :: 0x5B :: 0x30 :: 0x3B :: 0x34 :: 0x6D :: rest =>
    0x1B :: 0x5B :: 0x30 :: 0x6D :: ununderline rest
  | 0x1B :: 0x5B :: 0x30 :: 0x3B :: 0x34 :: 0x3B :: rest =>
    0x1B :: 0x5B :: 0x30 :: 0x3B :: ununderline rest
  | byte :: rest => byte :: ununderline rest
  | [] => []

@[expose]
def underlineAll : List UInt8 → List UInt8
  | 0x1B :: 0x5B :: 0x30 :: 0x6D :: rest =>
    0x1B :: 0x5B :: 0x30 :: 0x3B :: 0x34 :: 0x6D :: underlineAll rest
  | byte :: rest => byte :: underlineAll rest
  | [] => []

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

@[expose]
def overflowMarks : Nat → List UInt8 → List UInt8
  | run, 0xCC :: 0x81 :: rest =>
    0xCC :: 0x81 :: ((if run = 7 then [0xCC, 0x81] else []) ++ overflowMarks (run + 1) rest)
  | _, byte :: rest => byte :: overflowMarks 0 rest
  | _, [] => []

@[expose]
def nameAlone (record : List (String × String)) : List (String × String) :=
  (record.lookup "name").elim record fun name => [("name", name)]

@[expose]
def namesAlone (snapshot : Snapshot) : Snapshot :=
  { snapshot with
    records := if snapshot.layout.isSome then snapshot.records.map nameAlone else snapshot.records }

end Linger.Selector.Picker

namespace Linger.Selector

namespace Machine

@[expose]
def fixed (Sel : Machine) : Machine := { Sel with step := fun _ _ => .attach "s" }

@[expose]
def createsEmpty (Sel : Machine) : Machine := { Sel with step := fun _ _ => .create "" }

@[expose]
def createsAny (Sel : Machine) : Machine :=
  { Sel with step := Picker.createsAny Sel.step Sel.matchCount }

@[expose]
def createsFolded (Sel : Machine) : Machine :=
  { Sel with
    step := fun s key =>
      match Sel.step s key with
      | .create target => .create (target.map Char.toLower)
      | outcome => outcome }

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

@[expose]
def eofCancels (Sel : Machine) : Machine := { Sel with step := Picker.eofCancels Sel.step }

@[expose]
def cancelling (Sel : Machine) : Machine := { Sel with step := fun _ _ => .cancel }

@[expose]
def cancelAccepts (Sel : Machine) : Machine :=
  { Sel with
    step := fun s key =>
      match key with
      | .cancel => Sel.step s .accept
      | key => Sel.step s key }

@[expose]
def clamped (Sel : Machine) : Machine := { Sel with step := Picker.clamped Sel.step }

@[expose]
def upStops (Sel : Machine) : Machine :=
  { Sel with
    step := fun s key =>
      match key with
      | .up => .stay { s with cursor := s.cursor - 1 }
      | key => Sel.step s key }

@[expose]
def inert (Sel : Machine) : Machine := { Sel with step := Picker.inert }

@[expose]
def deaf (Sel : Machine) : Machine := { Sel with step := Picker.deaf Sel.step }

@[expose]
def queryLength (Sel : Machine) : Machine := { Sel with matchCount := fun s => s.query.length }

@[expose]
def cursorCount (Sel : Machine) : Machine := { Sel with matchCount := fun s => s.cursor }

@[expose]
def resorting (Sel : Machine) : Machine :=
  { Sel with
    relist := fun s _ ordered descriptions =>
      { s with
        candidates := ordered, descriptions } }

@[expose]
def relistClears (Sel : Machine) : Machine :=
  { Sel with
    relist := fun s resort ordered descriptions =>
      { Sel.relist s resort ordered descriptions with query := "" } }

@[expose]
def staleDescriptions (Sel : Machine) : Machine :=
  { Sel with relist := fun s resort ordered _ => Sel.relist s resort ordered s.descriptions }

@[expose]
def relistsTop (Sel : Machine) : Machine :=
  { Sel with
    relist := fun s resort ordered descriptions =>
      { Sel.relist s resort ordered descriptions with cursor := 0 } }

@[expose]
def relistsReadOnly (Sel : Machine) : Machine :=
  { Sel with relist := Picker.readOnly Sel.rows Sel.relist }

@[expose]
def listedOrder (Sel : Machine) : Machine :=
  { Sel with
    enter := fun s _ focus ordered descriptions => Sel.enter s ordered focus ordered descriptions }

@[expose]
def enterClears (Sel : Machine) : Machine :=
  { Sel with
    enter := fun s shown focus ordered descriptions =>
      { Sel.enter s shown focus ordered descriptions with query := "" } }

@[expose]
def focusAlways (Sel : Machine) : Machine :=
  { Sel with
    enter := fun s shown focus ordered descriptions =>
      { Sel.enter { s with query := "" } shown focus ordered descriptions with query := s.query } }

@[expose]
def toTop (Sel : Machine) : Machine :=
  { Sel with
    enter := fun s _ _ ordered descriptions =>
      { s with
        candidates := ordered, descriptions, cursor := 0 } }

@[expose]
def undescribed (Sel : Machine) : Machine :=
  { Sel with enter := fun s shown focus ordered _ => Sel.enter s shown focus ordered [] }

@[expose]
def entersReadOnly (Sel : Machine) : Machine :=
  { Sel with
    enter := fun s shown focus ordered descriptions =>
      { Sel.enter s shown focus ordered descriptions with allowCreate := false } }

@[expose]
def createsLast (Sel : Machine) : Machine :=
  { Sel with
    rows := fun s =>
      let (listed, created) := (Sel.rows s).partition Picker.Item.listed
      listed ++ created }

@[expose]
def exactOnly (Sel : Machine) : Machine :=
  { Sel with
    rows := fun s =>
      let (matched, rest) := (Sel.rows s).splitAt (Sel.matchCount s)
      matched ++ rest.filter (!·.listed) }

@[expose]
def listsUnranked (Sel : Machine) : Machine :=
  { Sel with
    rows := fun s =>
      (s.candidates.map .existing).filter (Sel.rows s).contains ++ (Sel.rows s).filter (!·.listed) }

@[expose]
def describesNone (Sel : Machine) : Machine := { Sel with descriptions := fun _ => [] }

@[expose]
def repaintsAll (Sel : Machine) : Machine :=
  { Sel with
    update := fun _ after =>
      [0x1B, 0x5B, 0x48, 0x1B, 0x5B, 0x32, 0x4A] ++ (after.intersperse [0x0D, 0x0A]).flatten }

@[expose]
def selfUpdate (Sel : Machine) : Machine :=
  { Sel with update := fun _ after => Sel.update after after }

@[expose]
def forgetsFrame (Sel : Machine) : Machine :=
  { Sel with update := fun _ after => Sel.update [] after }

@[expose]
def framedTwice (Sel : Machine) : Machine :=
  { Sel with
    frame := fun state snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      Sel.frame state snapshot statusOf loaded paint savedTmux remoteAge cols rows ++
        Sel.frame state snapshot statusOf loaded paint savedTmux remoteAge cols rows }

@[expose]
def paddedRows (Sel : Machine) : Machine :=
  { Sel with
    frameRows := fun state snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Sel.frameRows state snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
        (Terminal.Vt.Ref.csi [0] 0x6D ++ ·) }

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

@[expose]
def unsized (Sel : Machine) : Machine :=
  { Sel with
    frame := fun state snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      if 1 ≤ cols ∧ cols ≤ 1000 ∧ 1 ≤ rows ∧ rows ≤ 1000 then
        Sel.frame state snapshot statusOf loaded paint savedTmux remoteAge cols rows
      else [] }

@[expose]
def leavesAlt (Sel : Machine) : Machine :=
  { Sel with
    frame := fun state snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      if 1 ≤ cols ∧ cols ≤ 1000 ∧ 1 ≤ rows ∧ rows ≤ 1000 then
        Sel.frame state snapshot statusOf loaded paint savedTmux remoteAge cols rows
      else
        (Terminal.Vt.Ref.Seq.set .alt false).bytes ++
          Sel.frame state snapshot statusOf loaded paint savedTmux remoteAge cols rows }

@[expose]
def cupShort (Sel : Machine) : Machine :=
  { Sel with
    update := fun before after =>
      ((List.range after.length).map fun y =>
          if before[y]? = after[y]? then []
          else Terminal.Vt.Ref.csi [y + 1] 0x48 ++ after[y]?.getD []).flatten }

@[expose]
def tallUpdate (Sel : Machine) : Machine :=
  { Sel with
    update := fun before after => if after.length ≤ 1000 then Sel.update before after else [] }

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

@[expose]
def polling (Sel : Machine) : Machine := { Sel with fetch := fun _ _ => true }

@[expose]
def ownList (Sel : Machine) : Machine := { Sel with parseSnapshot := Picker.ownList }

@[expose]
def unheld (Sel : Machine) : Machine := { Sel with hold := fun _ incoming _ => incoming }

@[expose]
def resetFrames (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      [0x1B, 0x63] ++ Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows }

@[expose]
def resetUpdates (Sel : Machine) : Machine :=
  { Sel with update := fun before after => [0x1B, 0x63] ++ Sel.update before after }

@[expose]
def resetOnEnter (Sel : Machine) : Machine := { Sel with enterAnsi := [0x1B, 0x63] }

@[expose]
def resetOnExit (Sel : Machine) : Machine := { Sel with exitAnsi := [0x1B, 0x63] }

@[expose]
def drawsOver (Sel : Machine) : Machine := { Sel with enterAnsi := [] }

@[expose]
def charsetsKept (Sel : Machine) : Machine :=
  { Sel with
    enterAnsi :=
      ([.set .alt true, .set .cursor false, .set .paste true] : List Terminal.Vt.Ref.Seq).flatMap
        Terminal.Vt.Ref.Seq.bytes }

@[expose]
def regionKept (Sel : Machine) : Machine :=
  { Sel with
    enterAnsi :=
      ([.set .alt true, .designate false false, .designate true false, .shift false,
              .set .cursor false, .set .paste true] :
            List Terminal.Vt.Ref.Seq).flatMap
        Terminal.Vt.Ref.Seq.bytes }

@[expose]
def zeroRegion (Sel : Machine) : Machine :=
  { Sel with
    enterAnsi :=
      Terminal.Vt.Ref.Seq.bytes (.set .alt true) ++ Terminal.Vt.Ref.csi [0, 0] 0x72 ++
        ([.designate false false, .designate true false, .shift false, .set .cursor false,
                .set .paste true] :
              List Terminal.Vt.Ref.Seq).flatMap
          Terminal.Vt.Ref.Seq.bytes }

@[expose]
def takesWithout (r : Terminal.Render.Reset) (Sel : Machine) : Machine :=
  { Sel with
    enterAnsi := (r.without Linger.Selector.Picker.takeover).flatMap Terminal.Render.Write.bytes }

@[expose]
def modifyKept (Sel : Machine) : Machine :=
  { Sel with
    enterAnsi :=
      (Terminal.Render.inputOff ++
              Terminal.Keys.pop :: .csi true [1049] [] 0x68 :: Terminal.Keys.pop :: Picker.canvas :
            List Terminal.Render.Write).flatMap
        Terminal.Render.Write.bytes }

@[expose]
def takenFlagsKept (Sel : Machine) : Machine :=
  { Sel with
    enterAnsi :=
      (Terminal.Render.inputOff ++
              Terminal.Keys.reset ::
                .csi true [1049] [] 0x68 :: Terminal.Keys.pop :: Picker.canvas :
            List Terminal.Render.Write).flatMap
        Terminal.Render.Write.bytes }

@[expose]
def shownFlagsKept (Sel : Machine) : Machine :=
  { Sel with
    enterAnsi :=
      (Terminal.Render.inputQuiet ++ .csi true [1049] [] 0x68 :: Picker.canvas :
            List Terminal.Render.Write).flatMap
        Terminal.Render.Write.bytes }

@[expose]
def keepsScreen (Sel : Machine) : Machine := { Sel with exitAnsi := [] }

@[expose]
def unbound (Sel : Machine) : Machine := { Sel with keyOf := fun _ => none }

@[expose]
def ctrlCAccepts (Sel : Machine) : Machine := { Sel with keyOf := Picker.ctrlCAccepts Sel.keyOf }

@[expose]
def ctrlDCancels (Sel : Machine) : Machine := { Sel with keyOf := Picker.ctrlDCancels Sel.keyOf }

@[expose]
def erasesRows (Sel : Machine) : Machine :=
  { Sel with
    frameRows := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
        ([0x1B, 0x5B, 0x32, 0x4B] ++ ·) }

@[expose]
def blank (Sel : Machine) : Machine :=
  { Sel with
    frame := fun _ _ _ _ _ _ _ _ _ => []
    frameRows := fun _ _ _ _ _ _ _ _ _ => [] }

@[expose]
def hidesQuery (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s => Sel.frame { s with query := "" }
    frameRows := fun s => Sel.frameRows { s with query := "" } }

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

@[expose]
def fixedCursor (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s => Sel.frame { s with cursor := 0 }
    frameRows := fun s => Sel.frameRows { s with cursor := 0 } }

@[expose]
def alwaysColors (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded _ savedTmux remoteAge cols rows =>
      Sel.frame s snapshot statusOf loaded .colors savedTmux remoteAge cols rows
    frameRows := fun s snapshot statusOf loaded _ savedTmux remoteAge cols rows =>
      Sel.frameRows s snapshot statusOf loaded .colors savedTmux remoteAge cols rows }

@[expose]
def neverColors (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded _ savedTmux remoteAge cols rows =>
      Sel.frame s snapshot statusOf loaded .attributes savedTmux remoteAge cols rows
    frameRows := fun s snapshot statusOf loaded _ savedTmux remoteAge cols rows =>
      Sel.frameRows s snapshot statusOf loaded .attributes savedTmux remoteAge cols rows }

@[expose]
def faintless (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      Sel.frame s snapshot statusOf loaded (if paint = .attributes then .plain else paint) savedTmux
        remoteAge cols rows
    frameRows := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      Sel.frameRows s snapshot statusOf loaded (if paint = .attributes then .plain else paint)
        savedTmux remoteAge cols rows }

@[expose]
def unreversed (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      Picker.unreverse (Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows)
    frameRows := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
        Picker.unreverse }

@[expose]
def ununderlined (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      Picker.ununderline (Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows)
    frameRows := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
        Picker.ununderline }

@[expose]
def underlinesAll (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      Picker.underlineAll (Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows)
    frameRows := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
        Picker.underlineAll }

@[expose]
def shaped (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Terminal.Vt.Ref.Seq.shape 0).bytes ++
        Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows }

@[expose]
def titled (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Terminal.Vt.Ref.Seq.title false "linger").bytes ++
        Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows }

@[expose]
def unpasted (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Terminal.Vt.Ref.Seq.set .paste false).bytes ++
        Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows }

@[expose]
def cursorShown (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Terminal.Vt.Ref.Seq.set .cursor true).bytes ++
        Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows }

@[expose]
def rowsUnpasted (Sel : Machine) : Machine :=
  { Sel with
    frameRows := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
        (· ++ (Terminal.Vt.Ref.Seq.set .paste false).bytes) }

@[expose]
def notified (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Terminal.Stream.Token.osc "9;linger".toUTF8.data.toList true).bytes ++
        Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows }

@[expose]
def unblinked (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Terminal.Stream.Token.csi (some 0x3F) [12] 0x6C).bytes ++
        Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows }

@[expose]
def synced (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Terminal.Vt.Ref.Seq.set .sync true).bytes ++
        Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows }

@[expose]
def belled (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      Terminal.Vt.Ref.Seq.bel.bytes ++
        Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows }

@[expose]
def saved (Sel : Machine) : Machine :=
  { Sel with
    frame := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      Terminal.Vt.Ref.Seq.decsc.bytes ++
        Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows }

@[expose]
def rowsNotified (Sel : Machine) : Machine :=
  { Sel with
    frameRows := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
        (· ++ (Terminal.Stream.Token.osc "9;linger".toUTF8.data.toList true).bytes) }

@[expose]
def underlineColoured (Sel : Machine) : Machine :=
  { Sel with
    frameRows := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
        (Picker.colourUnderline 0) }

@[expose]
def rowsMarked (Sel : Machine) : Machine :=
  { Sel with
    frameRows := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
        ((Terminal.Stream.Token.char '\u0301').bytes ++ ·) }

@[expose]
def rowsOverridden (Sel : Machine) : Machine :=
  { Sel with
    frameRows := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
        ((Terminal.Stream.Token.char '\u202E').bytes ++ ·) }

@[expose]
def marksOverflowed (Sel : Machine) : Machine :=
  { Sel with
    frameRows := fun s snapshot statusOf loaded paint savedTmux remoteAge cols rows =>
      (Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
        (Picker.overflowMarks 0) }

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

@[expose]
def failsPartial (Sel : Machine) : Machine :=
  { Sel with takes := fun _ status => status == Linger.Os.Answer.standard .done }

@[expose]
def takesAny (Sel : Machine) : Machine := { Sel with takes := fun _ _ => true }

end Machine

end Linger.Selector
