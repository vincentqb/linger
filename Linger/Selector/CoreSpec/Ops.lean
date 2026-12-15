module

public import Linger.Selector.CoreSpec
public import Terminal.CoreSpec.Ops

public section

/-! # What the chooser's headlines state of an emulator's operations

The terminals the chooser draws on (`Ready`), what its frames show (`Shows.on`) and what of a
terminal they keep (`Rest`, `Confined`), of an emulator's operations and its renderer's as one
bundle (`Terminal.Ops`), so that a headline names the bundle once: `Shows.on` passes `Shows` of
`Linger.Selector.CoreSpec` the bundle's fields, beside `Confined`. -/

namespace Linger.Selector.Picker

/-- The terminals the chooser draws on, of an emulator's operations `T` (`Terminal.Ops`): a live
state (`Terminal.Vt.Live`) between control sequences and characters, without insert or origin
mode, with autowrap, a scroll region that is the whole screen and ASCII character sets in G0 and
G1. -/
@[expose, reducible]
def Ready {V : Type} (T : Terminal.Ops V) (v : V) : Prop :=
  Terminal.Vt.Live T.init T.feed T.resize T.quiesce T.Decodable v ∧
    T.atBoundary v = true ∧
    (T.getModes v).insert = false ∧
    (T.getModes v).wrap = true ∧
    (T.getModes v).origin = false ∧
    (T.stick v).top = 0 ∧
    (T.stick v).bot = T.rowCount v - 1 ∧ (T.stick v).g0 = false ∧ (T.stick v).g1 = false

/-- The rest of a terminal, as an emulator's operations `T` show it (`Terminal.Ops`): all they show
of it but its rows and its cursor's place, which are its size, its modes, its `Sticky` fields (the
scroll region, the character sets and which screen is current among them), its window title and
whether it sits between control sequences and characters. -/
@[expose, reducible]
def Rest {V : Type} (T : Terminal.Ops V) (v : V) :
    Nat × Nat × Terminal.Vt.Modes × Terminal.Vt.Sticky × String × Bool :=
  (T.colCount v, T.rowCount v, T.getModes v, T.stick v, T.windowTitle v, T.atBoundary v)

/-- **A frame keeps the rest of the terminal it draws on** (`Rest`), of an emulator's operations
`T` (`Terminal.Ops`) and the chooser's parts `Sel`. Written over a terminal the chooser draws on
(`Ready T`), a frame of any state leaves the rest as it was, and so does an update from any rows
to that frame's rows. So a frame changes only the terminal's rows, its cursor and its pen, and
only a visit's start and end change the rest. A frame may still write what changes none of the
rest, and this does not refuse it: (a) an OSC 9 notification; (b) a set or a reset of a mode the
emulator does not record, among them the cursor's blinking (`?12`), reverse video (`?5`),
autorepeat (`?8`), 132 columns (`?3`) and send/receive (SRM, 12); (c) a synchronized update left
open (`?2026h`), which changes no state a screen holds; (d) BEL, whose bell the emulator holds as
its activity signal; and (e) a save of the cursor, DECSC (`ESC 7`, `CSI ? 1048 h`) or SCOSC
(`CSI s`). -/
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
        ∀ before : List (List UInt8),
          Rest T
              (T.feed v
                (Sel.update before
                  (Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge (T.colCount v)
                    (T.rowCount v)))) =
            Rest T v

/-- **Each frame shows what the chooser's state says** (`Shows`) **and keeps the rest of the
terminal** (`Confined`), on an emulator's operations `T` (`Terminal.Ops`): the chooser draws on
the terminals `Ready T` admits, which `T` feeds and whose rows and size it gives, and `T` gives how
wide a character is; of the chooser's parts `Sel`, statuses `S`, listings `L` and the aligner
`align`, which marks the characters of a target a query matches. -/
@[expose, reducible]
def Shows.on {V : Type} (T : Terminal.Ops V) (Sel : Machine) (S : Linger.Display.Statuses)
    (L : Linger.Display.Listings) (align : String → String → Option Fuzzy.Alignment) : Prop :=
  Shows Sel (Ready T) T.feed T.getRow T.colCount T.rowCount S L T.charWidth align ∧ Confined T Sel

end Linger.Selector.Picker
