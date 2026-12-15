module

public import Linger.Selector.CoreSpec
public import Terminal.CoreSpec.Ops

public section

/-! # What the chooser's headlines state of an emulator's operations

The terminals the chooser draws on (`Ready`) and what its frames show (`Shows.on`), of an
emulator's operations and its renderer's as one bundle (`Terminal.Ops`), so that a headline names
the bundle once: `Shows.on` passes `Shows` of `Linger.Selector.CoreSpec` the bundle's fields. -/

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

/-- **Each frame shows what the chooser's state says** (`Shows`), on an emulator's operations `T`
(`Terminal.Ops`): the chooser draws on the terminals `Ready T` admits, which `T` feeds and whose
rows and size it gives, and `T` gives how wide a character is; of the chooser's parts `Sel`,
statuses `S`, listings `L` and the aligner `align`, which marks the characters of a target a query
matches. -/
@[expose, reducible]
def Shows.on {V : Type} (T : Terminal.Ops V) (Sel : Machine) (S : Linger.Display.Statuses)
    (L : Linger.Display.Listings) (align : String → String → Option Fuzzy.Alignment) : Prop :=
  Shows Sel (Ready T) T.feed T.getRow T.colCount T.rowCount S L T.charWidth align

end Linger.Selector.Picker
