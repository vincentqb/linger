module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.Session
public import Linger.Selector.CoreSpec.Ops
public import Terminal.CoreSpec.Ops

public section

/-! # What headlines over a terminal state of an emulator's operations

Each predicate here passes one of `Linger.App.CoreSpec` or `Linger.App.CoreSpec.Session` the
fields of an emulator's operations and its renderer's as one bundle (`Terminal.Ops`), so that a
headline names the bundle once: what `serve`'s subscriptions show of the terminals it serves
(`Serve.SubscriptionsExact.of`), the looks an executor tells a table (`Serve.Table.Told.of`) and
what the table sends of them (`Serve.Table.Sent.of`), what a history's watch keeps of a restart
(`Serve.Resumes.of`), and the chooser's views, over the terminals it draws on
(`ViewsStable.on`). -/

namespace Linger.App.Serve

/-- **Subscriptions are exact** (`SubscriptionsExact`), of an emulator's operations `T`
(`Terminal.Ops`), whose live terminals are those its fresh screens, feeds, resizes, forgetting of
partial parser state and decoder's door reach (`Terminal.Vt.Live`) and whose fields give the other
terminal parameters of the same names, and of the connection `M`, its JSON `J`, the command line
`C`, what `serve` shows of a terminal `Sc`, linger as a remote host's client `R`, serve-table 2's
peer `P` and the session machine `S`, whose ending's fields (`Session.Machine.endingFields`) a
watch's end shows. -/
@[expose, reducible]
def SubscriptionsExact.of {V Q : Type} {W : Session.Wire.Codec} (T : Terminal.Ops V) (M : Machine W)
    (J : Json) (C : Cli) (Sc : Screener V) (R : RemoteClient) (P : Table.Peer.Machine)
    (S : Session.Machine V Q) : Prop :=
  SubscriptionsExact (Terminal.Vt.Live T.init T.feed T.resize T.quiesce T.Decodable) T.screenText
    T.rowCount T.getRow T.cursorPos T.getModes T.windowTitle T.textChar T.rowText M J C Sc R
    T.colCount T.utf8s T.trim P S.endingFields

/-- **The looks an executor tells a table** (`Table.Told`), of an emulator's operations `T`
(`Terminal.Ops`), whose live terminals are those its fresh screens, feeds, resizes, forgetting of
partial parser state and decoder's door reach (`Terminal.Vt.Live`), of what `serve` shows of a
terminal `Sc` and of the connection `M`, from its start. -/
@[expose, reducible]
def Table.Told.of {V : Type} {W : Session.Wire.Codec} (T : Terminal.Ops V) (Sc : Screener V)
    (M : Machine W) (key : Id) (evs : List Event) (states : List V)
    (told : List (List (Option Terminal.Mediation.Clip))) : Prop :=
  Table.Told (Terminal.Vt.Live T.init T.feed T.resize T.quiesce T.Decodable) T.feed T.resize
    T.quiesce Sc.grid Sc.history Sc.clips M.watching M.step key none M.init evs states told

/-- **A table sends what passed, exactly, in frames serve-table 2 admits** (`Table.Sent`), of an
emulator's operations `T` (`Terminal.Ops`), of what `serve` shows of a terminal `Sc` and of the
connection `M`, from its start, before any look and any frame. -/
@[expose, reducible]
def Table.Sent.of {V : Type} {W : Session.Wire.Codec} (T : Terminal.Ops V) (Sc : Screener V)
    (M : Machine W) (key : Id) (evs : List Event) (states : List V)
    (told : List (List (Option Terminal.Mediation.Clip))) : Prop :=
  Table.Sent T.scrollback T.pushes T.takes T.erases Sc.runs M.watching M.step key none {} [] [] []
    M.init evs states told

/-- **A history's watch keeps what a restart missed** (`Resumes`), of an emulator's operations `T`
(`Terminal.Ops`), which feed its mirror the repaint and give the history it then holds, and of what
`serve` shows of a terminal `Sc`. -/
@[expose, reducible]
def Resumes.of {V : Type} (T : Terminal.Ops V) (Sc : Screener V) : Prop :=
  Resumes T.feed T.scrollback Sc

end Linger.App.Serve

namespace Linger.App

/-- **A view changes only on an event that changes its meaning** (`ViewsStable`), on an emulator's
operations `T` (`Terminal.Ops`): the chooser draws on the terminals `Selector.Picker.Ready T`
admits, which `T` feeds and whose rows and size it gives; of the chooser's parts `Sel`, a session
machine `M` and listings `L`. -/
@[expose, reducible]
def ViewsStable.on {U V Plan : Type} (T : Terminal.Ops U) (Sel : Selector.Machine)
    (M : Session.Machine V Plan) (L : Display.Listings) : Prop :=
  ViewsStable.of Sel (Selector.Picker.Ready T) T.feed T.getRow T.colCount T.rowCount M L

end Linger.App
