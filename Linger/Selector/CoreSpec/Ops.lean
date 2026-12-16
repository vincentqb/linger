module

public import Linger.Selector.CoreSpec
public import Terminal.CoreSpec.Ops
public import Terminal.CoreSpec.Classes

public section

/-! # What the chooser's headlines state of an emulator's operations

The terminals the chooser takes (`Taken`) and those it draws on (`Ready`), into which its takeover
turns the first (`Readies`), what its frames show (`Shows.on`), what of a terminal they keep
(`Rest`, `Confined`) and what they write (`Drawing`), of an emulator's
operations and its renderer's as one bundle (`Terminal.Ops`), so that a headline names the bundle
once: `Shows.on` passes `Shows` of `Linger.Selector.CoreSpec` the bundle's fields, beside
`Confined` and `Readies`. -/

namespace Linger.Selector.Picker

/-- The terminals the chooser takes, of an emulator's operations `T` (`Terminal.Ops`): a live
state (`Terminal.Vt.Live`) between control sequences and characters, without insert or origin
mode, with autowrap and a scroll region that is the whole screen, in whatever character sets a
program left in G0 and G1. -/
@[expose, reducible]
def Taken {V : Type} (T : Terminal.Ops V) (v : V) : Prop :=
  Terminal.Vt.Live T.init T.feed T.resize T.quiesce T.Decodable v ∧
    T.atBoundary v = true ∧
    (T.getModes v).insert = false ∧
    (T.getModes v).wrap = true ∧
    (T.getModes v).origin = false ∧ (T.stick v).top = 0 ∧ (T.stick v).bot = T.rowCount v - 1

/-- The terminals the chooser draws on, of an emulator's operations `T` (`Terminal.Ops`): one it
takes (`Taken`), with ASCII character sets in G0 and G1. -/
@[expose, reducible]
def Ready {V : Type} (T : Terminal.Ops V) (v : V) : Prop :=
  Taken T v ∧ (T.stick v).g0 = false ∧ (T.stick v).g1 = false

/-- **Taking a terminal readies it**, of an emulator's operations `T` (`Terminal.Ops`) and the
chooser's parts `Sel`: what the chooser writes as it takes a terminal (`Machine.enterAnsi`) makes
any terminal it takes (`Taken`) one it draws on (`Ready`), whatever character sets a program left
in G0 and G1, so that a frame's characters are drawn as themselves, none as a line or a symbol of
DEC Special Graphics. -/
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

/-- **Each frame shows what the chooser's state says** (`Shows`) **and keeps the rest of the
terminal, writing only what draws** (`Confined`), **on the terminals its takeover readies**
(`Readies`), on an emulator's operations `T` (`Terminal.Ops`): the chooser draws on the terminals
`Ready T` admits, which `T` feeds and whose rows and size it gives, and `T` gives how wide a
character is, and what it writes as it takes a terminal makes any terminal it takes one of those;
of the chooser's parts `Sel`, statuses `S`, listings `L` and the aligner `align`, which marks the
characters of a target a query matches. -/
@[expose, reducible]
def Shows.on {V : Type} (T : Terminal.Ops V) (Sel : Machine) (S : Linger.Display.Statuses)
    (L : Linger.Display.Listings) (align : String → String → Option Fuzzy.Alignment) : Prop :=
  Shows Sel (Ready T) T.feed T.getRow T.colCount T.rowCount S L T.charWidth align ∧
    Confined T Sel ∧ Readies T Sel

end Linger.Selector.Picker
