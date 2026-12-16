module

public import Linger.Selector.CoreSpec
public import Terminal.CoreSpec.Ops
public import Terminal.CoreSpec.Classes

public section

/-! # What the chooser's headlines state of an emulator's operations

The terminals the chooser takes (`Taken`) and those it draws on (`Ready`), into which its takeover
turns the first (`Readies`), what its frames show (`Shows.on`), what of a terminal they keep
(`Rest`, `Confined`), what they write (`Drawing`) and how they paint each row and frame, update
rows and show each row's record (`Paints`), of an emulator's operations and its renderer's as one
bundle (`Terminal.Ops`), so that a headline names the bundle once: `Shows.on` passes `Shows` of
`Linger.Selector.CoreSpec` the bundle's fields, beside `Confined`, `Readies` and `Paints`, which
also takes the renderer's paint of a row. -/

namespace Linger.Selector.Picker

/-- The terminals the chooser takes, of an emulator's operations `T` (`Terminal.Ops`): a live
state (`Terminal.Vt.Live`) without insert mode and with autowrap, in whatever parser state, origin
mode, scroll region and character sets a program left: inside a control sequence or a string it
never ended, in origin mode, with a scroll region of a few rows, or with DEC Special Graphics in G0
or G1. -/
@[expose, reducible]
def Taken {V : Type} (T : Terminal.Ops V) (v : V) : Prop :=
  Terminal.Vt.Live T.init T.feed T.resize T.quiesce T.Decodable v ∧
    (T.getModes v).insert = false ∧ (T.getModes v).wrap = true

/-- The terminals the chooser draws on, of an emulator's operations `T` (`Terminal.Ops`): one it
takes (`Taken`), between control sequences and characters, with a scroll region that is the whole
screen and ASCII character sets in G0 and G1. -/
@[expose, reducible]
def Ready {V : Type} (T : Terminal.Ops V) (v : V) : Prop :=
  Taken T v ∧
    T.atBoundary v = true ∧
    (T.stick v).top = 0 ∧
    (T.stick v).bot = T.rowCount v - 1 ∧ (T.stick v).g0 = false ∧ (T.stick v).g1 = false

/-- **Taking a terminal readies it**, of an emulator's operations `T` (`Terminal.Ops`) and the
chooser's parts `Sel`: what the chooser writes as it takes a terminal (`Machine.enterAnsi`) makes
any terminal it takes (`Taken`) one it draws on (`Ready`), whatever parser state, scroll region and
character sets a program left, so that the takeover is read whole, as its first sequence's ESC
abandons any sequence or string a program left open, a frame's rows stay where it draws them, none
scrolled away by a line feed at the bottom of a smaller region, and its characters are drawn as
themselves, none as a line or a symbol of DEC Special Graphics. -/
@[expose, reducible]
def Readies {V : Type} (T : Terminal.Ops V) (Sel : Machine) : Prop :=
  ∀ v, Taken T v → Ready T (T.feed v Sel.enterAnsi)

/-- The rest of a terminal, as an emulator's operations `T` show it (`Terminal.Ops`): all they show
of it but its rows and its cursor's place, which are its size, its modes, its `Sticky` fields (the
scroll region, the character sets and which screen is current among them), its window title and
whether it sits between control sequences and characters. -/
@[expose, reducible]
def Rest {V : Type} (T : Terminal.Ops V) (v : V) :
    Nat × Nat × Terminal.Vt.Modes × Terminal.Vt.Sticky × String × Bool :=
  (T.colCount v, T.rowCount v, T.getModes v, T.stick v, T.windowTitle v, T.atBoundary v)

/-- The sequences of the model that draw (`Terminal.Vt.Ref.Seq`): a printable character, a format
character, CR, LF, CUP, CHA and SGR, which write a terminal's rows, move its cursor and set its
pen. No other sequence draws, BEL, a mode's set or reset, a save of the cursor and a title among
them. -/
@[expose]
def Draws : Terminal.Vt.Ref.Seq → Prop
  | .print _ | .format _ | .cr | .lf | .cup _ _ | .cha _ | .sgr _ => True
  | _ => False

/-- **Marks with room**, of tokens of the terminal's stream (`Terminal.Stream.Token`) after
`room` more marks have room: a character of no column (`Terminal.Vt.Ref.width`), a combining mark
or a format character, which a terminal draws with the character before it, comes right after a
character that takes a column, or after another mark, and at most eight come after one, as many as
a cell holds (`Terminal.Vt.Cell.marks`). So no mark comes first, after a control sequence or a
control, nor ninth. -/
@[expose]
def Marked : Nat → List Terminal.Stream.Token → Prop
  | _, [] => True
  | room, .char c :: ts =>
    if Terminal.Vt.Ref.width c = 0 then 0 < room ∧ Marked (room - 1) ts else Marked 8 ts
  | _, .text _ :: ts => Marked 8 ts
  | _, _ :: ts => Marked 0 ts

/-- **Bytes that only draw**: tokens of the terminal's stream (`Terminal.Stream.Token`), each well
formed (`Token.Ok`), and each one the terminal reads as sequences of the model that draw (`Draws`,
`Token.reads`) or a character from U+0080 whose drawing the model does not state, one of no column
or of two (`Departure.text`), each mark with room (`Marked`). So none of them tells, asks or
answers anything, nor sets or resets a mode, insert mode (IRM) among them, even one the bytes set
back, nor sets an attribute of the pen the model does not state, and each mark is drawn with the
character before it. -/
@[expose, reducible]
def Drawing (bytes : List UInt8) : Prop :=
  ∃ ts : List Terminal.Stream.Token,
    bytes = ts.flatMap Terminal.Stream.Token.bytes ∧
      (∀ t ∈ ts,
        t.Ok ∧
          ((∃ ss, t.reads = some ss ∧ ∀ s ∈ ss, Draws s) ∨
            ∃ c, t = .char c ∧ t.verdict = .departs .text)) ∧
      Marked 0 ts

/-- **A frame keeps the rest of the terminal it draws on** (`Rest`) **and only draws**
(`Drawing`), of an emulator's operations `T` (`Terminal.Ops`) and the chooser's parts `Sel`.
Written over a terminal the chooser draws on (`Ready T`), a frame of any state leaves the rest as
it was and writes only what draws, and so does an update from any rows to that frame's rows. So
a frame changes only the terminal's rows, its cursor and its pen, and only a visit's start and end
change the rest: frames and updates write only what draws, and no notification, bell, mode, saved
cursor or synchronized update. -/
@[expose, reducible]
def Confined {V : Type} (T : Terminal.Ops V) (Sel : Machine) : Prop :=
  ∀ (s : State) (snapshot : Snapshot) (statusOf : String → Display.Status.Status) (loaded : Bool)
    (paint : Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat) (v : V),
    Ready T v →
      Rest T
            (T.feed v
              (Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge (T.colCount v)
                (T.rowCount v))) =
          Rest T v ∧
        Drawing
          (Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge (T.colCount v)
            (T.rowCount v)) ∧
        ∀ before : List (List UInt8),
          Rest T
                (T.feed v
                  (Sel.update before
                    (Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge
                      (T.colCount v) (T.rowCount v)))) =
              Rest T v ∧
            Drawing
              (Sel.update before
                (Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge (T.colCount v)
                  (T.rowCount v)))

/-- **Each row a frame paints is the renderer's paint of the row it shows, and each frame is those
rows' paints, at every size; an update writes the rows that changed and nothing else; and each row
shows its record**, of an emulator's operations `T` (`Terminal.Ops`), the chooser's parts `Sel`,
statuses `S`, listings `L`, the aligner `align` and a renderer's paint of a row from a pen, with the
pen it leaves in effect (`rowAnsi`). Of any state and at every size, which the runtime passes as
the terminal reports it, from 0 by 0 up to 65535 columns and rows, whether or not a terminal the
chooser draws on has it: the rows a frame paints on a terminal `cols` wide and `rows` tall
(`Machine.frameRows`) are one for each of its rows, at least one, and row `y` is an SGR 0 and then
what `rowAnsi` writes from the default pen of the row that line `y` of the spec's `lines` shows
(`lineRow`), a blank row past the last line; and the frame (`Machine.frame`) is an SGR 0, the
cursor's home and those rows' paints, CR LF between them. An update from the rows `before` to the
rows `after` (`Machine.update`) writes, in order, for each row of `after` that is not the same row
of `before`, CUP to its row's first column (`CSI y ; 1 H`) and then the row, so it fixes an
update's bytes. And the fields of a listed target's row (`Machine.row`) are those of the first of
the snapshot's records that names it, or its name alone (`rowOf`), so each row a frame shows is
fixed from its record. -/
@[expose, reducible]
def Paints {V : Type} (T : Terminal.Ops V) (Sel : Machine) (S : Linger.Display.Statuses)
    (L : Linger.Display.Listings) (align : String → String → Option Fuzzy.Alignment)
    (rowAnsi : Terminal.Vt.Row → Terminal.Vt.Pen → List UInt8 × Terminal.Vt.Pen) : Prop :=
  (∀ (s : State) (snapshot : Snapshot) (statusOf : String → Linger.Display.Status.Status)
      (loaded : Bool) (paint : Linger.Display.Listing.Paint) (savedTmux : Bool)
      (remoteAge : Option Nat) (cols rows : Nat),
      Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge cols rows =
        (List.range (max 1 rows)).map fun y =>
          Terminal.Vt.Ref.csi [0] 0x6D ++
            (rowAnsi
                (lineRow T.charWidth cols
                  ((lines S L Sel.row T.charWidth align s snapshot statusOf loaded paint savedTmux
                        remoteAge rows).getD
                    y []))
                {}).1) ∧
    (∀ (s : State) (snapshot : Snapshot) (statusOf : String → Linger.Display.Status.Status)
      (loaded : Bool) (paint : Linger.Display.Listing.Paint) (savedTmux : Bool)
      (remoteAge : Option Nat) (cols rows : Nat),
      Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows =
        Terminal.Vt.Ref.csi [0] 0x6D ++ Terminal.Vt.Ref.csi [] 0x48 ++
          (((List.range (max 1 rows)).map fun y =>
                  (rowAnsi
                      (lineRow T.charWidth cols
                        ((lines S L Sel.row T.charWidth align s snapshot statusOf loaded paint
                              savedTmux remoteAge rows).getD
                          y []))
                      {}).1).intersperse
              [0x0D, 0x0A]).flatten) ∧
    (∀ before after : List (List UInt8),
      Sel.update before after =
        ((List.range after.length).map fun y =>
            if before[y]? = after[y]? then []
            else Terminal.Vt.Ref.csi [y + 1, 1] 0x48 ++ after[y]?.getD []).flatten) ∧
    ∀ (snapshot : Snapshot) (target : String), Sel.row snapshot target = rowOf snapshot target

/-- **Each frame shows what the chooser's state says** (`Shows`) **and keeps the rest of the
terminal, writing only what draws** (`Confined`), **on the terminals its takeover readies**
(`Readies`), **painting each row and each frame as the renderer paints the rows they show, at
every size, each update as a CUP to each row that changed and the row, and each row from its
record** (`Paints`), on an emulator's operations `T` (`Terminal.Ops`): the chooser draws on the
terminals `Ready T` admits, which `T` feeds and whose rows and size it gives, and `T` gives how
wide a character is, and what it writes as it takes a terminal makes any terminal it takes one of
those; of the chooser's parts `Sel`, statuses `S`, listings `L`, the aligner `align`, which marks
the characters of a target a query matches, and the renderer's paint of a row from a pen
(`rowAnsi`). -/
@[expose, reducible]
def Shows.on {V : Type} (T : Terminal.Ops V) (Sel : Machine) (S : Linger.Display.Statuses)
    (L : Linger.Display.Listings) (align : String → String → Option Fuzzy.Alignment)
    (rowAnsi : Terminal.Vt.Row → Terminal.Vt.Pen → List UInt8 × Terminal.Vt.Pen) : Prop :=
  Shows Sel (Ready T) T.feed T.getRow T.colCount T.rowCount S L T.charWidth align ∧
    Confined T Sel ∧ Readies T Sel ∧ Paints T Sel S L align rowAnsi

end Linger.Selector.Picker
