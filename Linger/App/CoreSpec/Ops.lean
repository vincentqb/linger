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
(`Serve.SubscriptionsExact.of`), and the chooser's views, over the terminals it draws on
(`ViewsStable.on`). -/

namespace Linger.App.Serve

/-- **Subscriptions are exact** (`SubscriptionsExact`), of an emulator's operations `T`
(`Terminal.Ops`), whose live terminals are those its fresh screens, feeds, resizes, forgetting of
partial parser state and decoder's door reach (`Terminal.Vt.Live`) and whose fields give the other
terminal parameters of the same names, and of the connection `M`, its JSON `J`, the command line
`C`, what `serve` shows of a terminal `Sc`, linger as a remote host's client `R`, serve-table 1's
peer `P` and the session machine `S`, whose ending's fields (`Session.Machine.endingFields`) a
watch's end shows. -/
@[expose, reducible]
def SubscriptionsExact.of {V Q : Type} {W : Session.Wire.Codec} (T : Terminal.Ops V) (M : Machine W)
    (J : Json) (C : Cli) (Sc : Screener V) (R : RemoteClient) (P : Table.Peer.Machine)
    (S : Session.Machine V Q) : Prop :=
  SubscriptionsExact (Terminal.Vt.Live T.init T.feed T.resize T.quiesce T.Decodable) T.screenText
    T.rowCount T.getRow T.cursorPos T.getModes T.windowTitle T.textChar T.rowText M J C Sc R
    T.colCount T.utf8s T.trim P S.endingFields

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
